#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
随墨录 DATA LAB 01 · A 股市场温度计（GitHub Actions 纯云端全自动引擎）
=======================================================================
完全脱离本地 Mac 电脑运行：
1. 腾讯批量行情接口 (qt.gtimg.cn) 3 秒同步全市场 5,500+ A 股当日收盘，自动除权连续化并滚动维持近 275 日矩阵
2. 上交所官方每日 ETF 份额 + 新浪 ETF 未复权收盘价 + 深交所 5 旗舰快照，算 60 日样本外稳健 Z-score (Median+MAD)
3. Playwright Chromium 渲染 1242×1660 瑞士风一页竖卡 + 1600×960 横图 + 响应式公网 index.html
4. 支持两阶段运行：
   - `--build-only`：拉数、算指标、出图、建网页（随后由 Actions push 到 GitHub Pages）
   - `--push-only` ：等待公网图片 HTTP 200 生效后，推微信 PushPlus + Gmail 原图附件（内置节假日防重发锁）
"""
from __future__ import annotations

import json
import os
import shutil
import smtplib
import sys
import time
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone, timedelta
from email.mime.image import MIMEImage
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from pathlib import Path
from typing import Dict, List, Tuple

import akshare as ak
import numpy as np
import pandas as pd
import requests
from playwright.sync_api import sync_playwright

REPO_ROOT = Path(__file__).resolve().parent.parent
CLOUD_DIR = REPO_ROOT / "cloud"
CARDS_DIR = REPO_ROOT / "cards"
CARDS_DIR.mkdir(parents=True, exist_ok=True)

BREADTH_HIST_PQ = CLOUD_DIR / "breadth_history.parquet"
CLOSES_MAT_PQ = CLOUD_DIR / "a_share_hfq_275d.parquet"
ADJ_META_PQ = CLOUD_DIR / "a_share_adj_meta.parquet"
SSE_SHARE_PQ = CLOUD_DIR / "sse_etf_shares.parquet"
SZSE_SHARE_PQ = CLOUD_DIR / "szse_etf_shares.parquet"
ETF_PRICE_PQ = CLOUD_DIR / "etf_prices.parquet"
STATE_FILE = CLOUD_DIR / "last_published_date.txt"
CAPTION_JSON = CLOUD_DIR / "latest_caption.json"
HISTORY_JSON = CLOUD_DIR / "thermometer_history.json"
DATA_JSON = REPO_ROOT / "data.json"

PUBLIC_BASE_URL = "https://enidw6768.github.io/suimolu-thermometer"
BJ_TZ = timezone(timedelta(hours=8))

BROAD_ETF_MAP: Dict[str, Dict[str, str]] = {
    "510300": {"name": "沪深300ETF华泰柏瑞", "index": "沪深300"},
    "510310": {"name": "沪深300ETF易方达", "index": "沪深300"},
    "510330": {"name": "沪深300ETF华夏", "index": "沪深300"},
    "510050": {"name": "上证50ETF华夏", "index": "上证50"},
    "510500": {"name": "中证500ETF南方", "index": "中证500"},
    "512100": {"name": "中证1000ETF南方", "index": "中证1000"},
    "560010": {"name": "中证1000ETF广发", "index": "中证1000"},
    "588000": {"name": "科创50ETF华夏", "index": "科创50"},
    "588080": {"name": "科创50ETF易方达", "index": "科创50"},
    "512050": {"name": "A500ETF基金华夏", "index": "中证A500"},
    "563360": {"name": "A500ETF华泰柏瑞", "index": "中证A500"},
    "588300": {"name": "双创50ETF南方", "index": "双创50"},
    "588330": {"name": "科创创业ETF华夏", "index": "双创50"},
}
INDEX_ORDER = ["沪深300", "上证50", "中证500", "中证1000", "科创50", "中证A500", "双创50"]

SZSE_BROAD_ETF_MAP: Dict[str, Dict[str, str]] = {
    "159915": {"name": "创业板ETF易方达", "index": "创业板"},
    "159949": {"name": "创业板50ETF华安", "index": "创业板"},
    "159919": {"name": "沪深300ETF嘉实", "index": "沪深300(深)"},
    "159845": {"name": "中证1000ETF华夏", "index": "中证1000(深)"},
    "159338": {"name": "A500ETF国泰", "index": "中证A500(深)"},
}

Z_WINDOW = 60


def fmt_signed(val: float, suffix: str = "", digits: int = 1) -> str:
    return f"{'+' if val > 0 else ''}{val:.{digits}f}{suffix}"


def fmt_date_short(d: str) -> str:
    d = str(d).replace("-", "")
    return f"{d[4:6]}-{d[6:8]}"


# ─────────────────────────── 1. 云端 A 股全市场宽度增量更新 ───────────────────────────
def fetch_tencent_batch(symbols: List[str]) -> Dict[str, Tuple[str, float, float]]:
    """一次拉取最多 350 只 A 股腾讯行情，返回 {symbol: (trade_date, close, prev_close)}。"""
    url = "https://qt.gtimg.cn/q=" + ",".join(symbols)
    headers = {"User-Agent": "Mozilla/5.0"}
    for attempt in range(3):
        try:
            r = requests.get(url, headers=headers, timeout=12)
            r.encoding = "gbk"
            out = {}
            for line in r.text.splitlines():
                if not line.startswith("v_") or '="' not in line:
                    continue
                lhs, rhs = line.split('="', 1)
                sym = lhs[2:].strip()
                parts = rhs.split("~")
                if len(parts) < 32:
                    continue
                try:
                    close = float(parts[3])
                    prev_close = float(parts[4])
                except ValueError:
                    continue
                dt_raw = parts[30].strip()[:8]
                if len(dt_raw) == 8 and dt_raw.isdigit() and close > 0:
                    out[sym] = (dt_raw, close, prev_close)
            return out
        except Exception:
            if attempt == 2:
                return {}
            time.sleep(0.8 * (attempt + 1))
    return {}


def update_a_share_breadth() -> Tuple[pd.DataFrame, List[str]]:
    """增量更新云端 275 日压缩收盘矩阵与全市场宽度历史表。"""
    bdf = pd.read_parquet(BREADTH_HIST_PQ)
    bdf["date"] = bdf["date"].astype(str)
    piv = pd.read_parquet(CLOSES_MAT_PQ)
    piv.index = piv.index.astype(str)
    meta = pd.read_parquet(ADJ_META_PQ)
    meta_map = {
        r["symbol"]: [str(r["last_date"]), float(r["last_raw_close"]), float(r["adj_factor"])]
        for _, r in meta.iterrows()
    }

    symbols = list(meta_map.keys())
    chunks = [symbols[i : i + 350] for i in range(0, len(symbols), 350)]
    quotes: Dict[str, Tuple[str, float, float]] = {}
    with ThreadPoolExecutor(max_workers=6) as pool:
        futs = [pool.submit(fetch_tencent_batch, ch) for ch in chunks]
        for fut in as_completed(futs):
            quotes.update(fut.result())

    print(f"[A-SHARE] 腾讯批量行情拉取成功：{len(quotes)}/{len(symbols)} 只")
    now_bj = datetime.now(BJ_TZ)
    today_bj_str = now_bj.strftime("%Y%m%d")
    market_closed_today = (now_bj.hour > 15) or (now_bj.hour == 15 and now_bj.minute >= 5)

    if len(quotes) >= 4000:
        date_counts = Counter(v[0] for v in quotes.values())
        top_date, top_cnt = date_counts.most_common(1)[0]
        last_mat_date = str(piv.index.max())
        print(f"[A-SHARE] 行情主日期={top_date} ({top_cnt}只) | 矩阵最新日期={last_mat_date} | 收盘状态={market_closed_today}")

        if top_date == today_bj_str and not market_closed_today:
            print(f"[A-SHARE] 当前为北京时间 {now_bj.strftime('%H:%M')}（15:05 收盘前），拒绝写入盘中临时价，保持上一收盘日 {last_mat_date}")
        elif top_date > last_mat_date and top_cnt >= 4000:
            new_row = {}
            up_cnt = 0
            valid_up = 0
            for sym, (dt_s, close, prev_c) in quotes.items():
                if dt_s != top_date or close <= 0:
                    continue
                if prev_c > 0:
                    valid_up += 1
                    if close > prev_c:
                        up_cnt += 1
                info = meta_map.get(sym)
                if info is None:
                    continue
                last_d, last_raw, adj = info
                # 除权除息自动无缝校正：若今日昨收与上次记录原始收盘差异 >0.5%，说明发生除权/分红
                if prev_c > 0 and last_raw > 0 and abs(prev_c / last_raw - 1.0) > 0.005:
                    adj = adj * (last_raw / prev_c)
                new_row[sym] = np.float32(close * adj)
                meta_map[sym] = [top_date, close, adj]

            row_s = pd.Series(new_row, name=top_date, dtype=np.float32)
            piv = pd.concat([piv, row_s.to_frame().T]).sort_index()
            piv = piv.tail(275).astype(np.float32)
            piv.to_parquet(CLOSES_MAT_PQ, compression="zstd")

            new_meta = pd.DataFrame(
                [
                    {"symbol": k, "last_date": v[0], "last_raw_close": v[1], "adj_factor": v[2]}
                    for k, v in meta_map.items()
                ]
            )
            new_meta.to_parquet(ADJ_META_PQ, index=False)

            # 计算当日精确宽度 (MA20 / MA60 / MA250)
            cur = piv.iloc[-1]
            valid_cur = cur.dropna()
            ma20 = piv.tail(20).mean(skipna=False)
            ma60 = piv.tail(60).mean(skipna=False)
            ma250 = piv.tail(250).mean(skipna=False)

            def _pct_above(ma_s: pd.Series) -> float:
                m = pd.concat([cur.rename("c"), ma_s.rename("m")], axis=1).dropna()
                return round(float((m["c"] > m["m"]).mean() * 100.0), 2) if len(m) else 0.0

            rec = {
                "date": top_date,
                "total_n": int(len(valid_cur)),
                "pct_up": round(up_cnt * 100.0 / valid_up, 2) if valid_up else 0.0,
                "pct_ma20": _pct_above(ma20),
                "pct_ma60": _pct_above(ma60),
                "pct_ma250": _pct_above(ma250),
            }
            bdf = pd.concat([bdf[bdf["date"] != top_date], pd.DataFrame([rec])], ignore_index=True)
            bdf = bdf.sort_values("date").reset_index(drop=True)
            bdf.to_parquet(BREADTH_HIST_PQ, index=False)
            print(f"[A-SHARE] 已增量写入 {top_date}: MA20={rec['pct_ma20']}% | MA60={rec['pct_ma60']}% | MA250={rec['pct_ma250']}%")
        else:
            print(f"[A-SHARE] 无新交易日（最新仍为 {last_mat_date}），跳过矩阵追加")
    else:
        print("[A-SHARE][WARN] 腾讯行情返回家数偏少，保留现有历史数据")

    # 计算严格样本外 2 年历史分位
    for col in ["pct_ma20", "pct_ma60", "pct_ma250"]:
        vals = bdf[col].values
        bdf[f"{col}_rank"] = [
            round(float((vals[max(0, i - 480) : i + 1] <= vals[i]).mean() * 100.0), 1)
            for i in range(len(vals))
        ]
    return bdf, bdf["date"].tolist()


# ─────────────────────────── 2. 上交所/深交所宽基 ETF 份额与稳健 Z-score ───────────────────────────
def fetch_sse_shares_one_day(date_str: str, codes: set[str]) -> pd.DataFrame:
    stat_date = f"{date_str[:4]}-{date_str[4:6]}-{date_str[6:]}"
    url = "https://query.sse.com.cn/commonQuery.do"
    params = {
        "isPagination": "true",
        "pageHelp.pageSize": "10000",
        "pageHelp.pageNo": "1",
        "pageHelp.beginPage": "1",
        "pageHelp.cacheSize": "1",
        "pageHelp.endPage": "1",
        "sqlId": "COMMON_SSE_ZQPZ_ETFZL_XXPL_ETFGM_SEARCH_L",
        "STAT_DATE": stat_date,
    }
    headers = {
        "Referer": "https://www.sse.com.cn/",
        "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/120.0.0.0 Safari/537.36",
    }
    for attempt in range(3):
        try:
            r = requests.get(url, params=params, headers=headers, timeout=15)
            r.raise_for_status()
            rows = []
            for item in r.json().get("result", []):
                code = str(item.get("SEC_CODE", "")).strip()
                if code in codes:
                    try:
                        rows.append({"date": date_str, "code": code, "shares": float(item["TOT_VOL"]) * 10000.0})
                    except (TypeError, ValueError, KeyError):
                        continue
            return pd.DataFrame(rows)
        except Exception as e:
            if attempt == 2:
                print(f"[SSE][WARN] {date_str} 拉取失败: {e}")
                return pd.DataFrame(columns=["date", "code", "shares"])
            time.sleep(1.0 * (attempt + 1))
    return pd.DataFrame(columns=["date", "code", "shares"])


def sync_etf_data(target_dates: List[str], latest_date: str) -> Tuple[pd.DataFrame, pd.DataFrame, dict]:
    codes = set(BROAD_ETF_MAP.keys())
    sh_df = pd.read_parquet(SSE_SHARE_PQ) if SSE_SHARE_PQ.exists() else pd.DataFrame(columns=["date", "code", "shares"])
    sh_df["date"] = sh_df["date"].astype(str)
    sh_df["code"] = sh_df["code"].astype(str)
    have_dates = set(sh_df["date"].unique())
    missing = [d for d in target_dates if d not in have_dates]
    if missing:
        print(f"[SSE] 需补拉 {len(missing)} 天份额: {missing}")
        frames = [fetch_sse_shares_one_day(d, codes) for d in missing]
        frames = [f for f in frames if len(f)]
        if frames:
            add_df = pd.concat(frames, ignore_index=True)
            sh_df = add_df if sh_df.empty else pd.concat([sh_df, add_df], ignore_index=True)
            sh_df = sh_df.drop_duplicates(["date", "code"], keep="last").sort_values(["code", "date"]).reset_index(drop=True)
            # 保留近 130 交易日，控体积
            keep_d = sorted(sh_df["date"].unique())[-130:]
            sh_df = sh_df[sh_df["date"].isin(keep_d)].reset_index(drop=True)
            sh_df.to_parquet(SSE_SHARE_PQ, index=False)
            print(f"[SSE] 更新完毕，最新日期 {sh_df['date'].max()}")
    else:
        # 云端实测探测一次最新日上交所连通性
        probe = fetch_sse_shares_one_day(latest_date, codes)
        print(f"[SSE] 连通性探针 ({latest_date}): 返回 {len(probe)} 只宽基 ETF")

    # 同步 ETF 价格（优先新浪，若失败用腾讯批量补当日价）
    px_df = pd.read_parquet(ETF_PRICE_PQ) if ETF_PRICE_PQ.exists() else pd.DataFrame(columns=["date", "code", "close", "amount"])
    px_df["date"] = px_df["date"].astype(str)
    px_df["code"] = px_df["code"].astype(str)
    if px_df.empty or px_df["date"].max() < latest_date:
        frames = []
        for code in BROAD_ETF_MAP:
            try:
                df_p = ak.fund_etf_hist_sina(symbol=f"sh{code}")
                df_p["date"] = pd.to_datetime(df_p["date"]).dt.strftime("%Y%m%d")
                df_p = df_p[df_p["date"] >= "20260101"][["date", "close", "amount"]].copy()
                df_p["code"] = code
                df_p["close"] = pd.to_numeric(df_p["close"], errors="coerce")
                df_p["amount"] = pd.to_numeric(df_p["amount"], errors="coerce")
                frames.append(df_p)
            except Exception as e:
                print(f"[PRICE][WARN] 新浪 {code} 失败: {e}")
        if frames:
            px_df = pd.concat(frames, ignore_index=True).drop_duplicates(["date", "code"], keep="last")
            px_df = px_df.sort_values(["code", "date"]).reset_index(drop=True)
            px_df.to_parquet(ETF_PRICE_PQ, index=False)
            print(f"[PRICE] 新浪 ETF 价格更新至 {px_df['date'].max()}")
        else:
            # 兜底：腾讯批量拉当日 ETF 收盘价
            qt_etf = fetch_tencent_batch([f"sh{c}" for c in BROAD_ETF_MAP])
            rows = [{"date": v[0], "code": k[2:], "close": v[1], "amount": np.nan} for k, v in qt_etf.items()]
            if rows:
                px_df = pd.concat([px_df, pd.DataFrame(rows)], ignore_index=True).drop_duplicates(["date", "code"], keep="last")
                px_df.to_parquet(ETF_PRICE_PQ, index=False)

    # 深交所快照累积
    sz_df = pd.read_parquet(SZSE_SHARE_PQ) if SZSE_SHARE_PQ.exists() else pd.DataFrame(columns=["date", "code", "shares", "nav", "aum_yi"])
    sz_df["date"] = sz_df["date"].astype(str)
    if latest_date not in set(sz_df["date"].unique()):
        try:
            raw_sz = ak.fund_etf_scale_szse()
            raw_sz["基金代码"] = raw_sz["基金代码"].astype(str).str.strip()
            sub = raw_sz[raw_sz["基金代码"].isin(set(SZSE_BROAD_ETF_MAP.keys()))]
            rows = []
            for _, r in sub.iterrows():
                sh = float(r["基金份额"]) if pd.notna(r["基金份额"]) else np.nan
                nv = float(r["净值"]) if pd.notna(r["净值"]) else np.nan
                rows.append({"date": latest_date, "code": str(r["基金代码"]), "shares": sh, "nav": nv,
                             "aum_yi": round(sh * nv / 1e8, 2) if pd.notna(sh) and pd.notna(nv) else np.nan})
            if rows:
                sz_df = pd.concat([sz_df, pd.DataFrame(rows)], ignore_index=True).drop_duplicates(["date", "code"], keep="last")
                sz_df.to_parquet(SZSE_SHARE_PQ, index=False)
                print(f"[SZSE] 记录 {latest_date} 深交所 5 旗舰快照（累计 {sz_df['date'].nunique()} 天）")
        except Exception as e:
            print(f"[SZSE][WARN] {e}")

    sz_summary = {"days_accumulated": int(sz_df["date"].nunique()) if len(sz_df) else 0}
    return sh_df, px_df, sz_summary


def compute_etf_flows(shares_df: pd.DataFrame, prices_df: pd.DataFrame) -> Tuple[pd.DataFrame, List[dict]]:
    m = shares_df.merge(prices_df, on=["date", "code"], how="inner").sort_values(["code", "date"])
    m["index_name"] = m["code"].map(lambda c: BROAD_ETF_MAP[c]["index"])
    m["etf_name"] = m["code"].map(lambda c: BROAD_ETF_MAP[c]["name"])
    m["prev_shares"] = m.groupby("code")["shares"].shift(1)
    m["prev_close"] = m.groupby("code")["close"].shift(1)
    m["share_pct"] = (m["shares"] - m["prev_shares"]) / m["prev_shares"]
    m["aum"] = m["shares"] * m["close"] / 1e8
    m["prev_aum"] = m["prev_shares"] * m["prev_close"] / 1e8
    m["aum_pct"] = (m["aum"] - m["prev_aum"]) / m["prev_aum"]

    split_mask = (m["share_pct"].abs() > 0.35) & (m["aum_pct"].abs() < 0.15)
    splits = [
        {"date": r["date"], "code": r["code"], "name": r["etf_name"]}
        for _, r in m[split_mask].iterrows()
    ]
    m["d_shares"] = m["shares"] - m["prev_shares"]
    m.loc[split_mask, "d_shares"] = 0.0
    m["flow_yi"] = m["d_shares"] * m["close"] / 1e8
    m = m.dropna(subset=["flow_yi"]).copy()

    idx_d = m.groupby(["date", "index_name"], as_index=False).agg(
        flow_yi=("flow_yi", "sum"), aum_yi=("aum", "sum"), n_etf=("code", "nunique")
    )
    tot_d = idx_d.groupby("date", as_index=False).agg(
        flow_yi=("flow_yi", "sum"), aum_yi=("aum_yi", "sum"), n_etf=("n_etf", "sum")
    )
    tot_d["index_name"] = "宽基合计"
    comb = pd.concat([idx_d, tot_d], ignore_index=True)

    parts = []
    for _, g in comb.groupby("index_name"):
        g = g.sort_values("date").copy()
        vals = g["flow_yi"].values
        n = len(vals)
        z_mad, z_std, pct_60 = np.full(n, np.nan), np.full(n, np.nan), np.full(n, np.nan)
        for i in range(20, n):
            past = vals[max(0, i - Z_WINDOW) : i]
            cur = vals[i]
            mu, sd = float(np.mean(past)), float(np.std(past, ddof=1))
            if sd > 1e-9:
                z_std[i] = (cur - mu) / sd
            med = float(np.median(past))
            scale = 1.4826 * float(np.median(np.abs(past - med)))
            z_mad[i] = (cur - med) / scale if scale > 1e-9 else ((cur - mu) / sd if sd > 1e-9 else np.nan)
            pct_60[i] = float((past <= cur).mean() * 100.0)
        g["z_score"] = z_mad
        g["std_z_score"] = z_std
        g["pct_rank_60d"] = pct_60
        g["flow_3d"] = g["flow_yi"].rolling(3, min_periods=1).sum()
        g["flow_5d"] = g["flow_yi"].rolling(5, min_periods=1).sum()
        streaks, cur_s = [], 0
        for v in vals:
            if v > 0.05:
                cur_s = cur_s + 1 if cur_s > 0 else 1
            elif v < -0.05:
                cur_s = cur_s - 1 if cur_s < 0 else -1
            else:
                cur_s = 0
            streaks.append(cur_s)
        g["streak_days"] = streaks
        parts.append(g)
    return pd.concat(parts, ignore_index=True), splits


def classify_regime(ma60: float) -> Dict[str, str]:
    if ma60 < 15.0:
        return {"zone": "冰点极冷区", "code": "FREEZE"}
    if ma60 < 30.0:
        return {"zone": "偏冷磨底区", "code": "COLD"}
    if ma60 < 65.0:
        return {"zone": "中性震荡区", "code": "NEUTRAL"}
    if ma60 < 80.0:
        return {"zone": "偏热拥挤区", "code": "WARM"}
    return {"zone": "过热警戒区", "code": "OVERHEAT"}


def build_verdict(ma60: float, tot_row: pd.Series, index_rows: List[dict]) -> Dict[str, str]:
    tot_z = float(tot_row["z_score"]) if pd.notna(tot_row["z_score"]) else 0.0
    tot_1d, tot_3d = float(tot_row["flow_yi"]), float(tot_row["flow_3d"])
    pos_3s = [r for r in index_rows if r["z_score"] is not None and r["z_score"] >= 3.0]
    neg_2s = [r for r in index_rows if r["z_score"] is not None and r["z_score"] <= -2.0]

    if ma60 < 15.0:
        if tot_z >= 2.0 or pos_3s:
            p_names = "、".join([r["index_name"] for r in pos_3s]) if pos_3s else "核心宽基"
            n_note = f"，但{'、'.join([r['index_name'] for r in neg_2s])}同步净流出（结构撕裂）" if neg_2s else ""
            return {
                "headline": f"冰点极冷 × {p_names}逆势脉冲",
                "action": f"全市场 MA60 宽度仅 {ma60:.2f}%（冰点极冷区，警惕地板恐慌割肉）；同日 {p_names} 触发 3σ 级异常净申购{n_note}。须盯紧未来 2–3 日资金是否持续净流入，排除单日做市/套利脉冲。",
            }
        if tot_1d > 0:
            return {
                "headline": "冰点极冷 × 宽基温和托底",
                "action": f"全市场 MA60 宽度仅 {ma60:.2f}%，处于历史极冷区；宽基 ETF 呈温和净申购但未达极端脉冲。左侧不盲目追涨，亦不在情绪冰点恐慌砍底仓。",
            }
        return {
            "headline": "冰点极冷 × 宽基尚未承接",
            "action": "市场宽度已入极冷区且宽基 ETF 仍呈净流出，属于典型的情绪阴跌/失血阶段。严控左侧抄底节奏，等待宽基连续 3 日净流入或右侧放量信号。",
        }
    if ma60 < 30.0:
        return (
            {"headline": "偏冷磨底 × 宽基连续托底", "action": "个股宽度仍偏弱，但宽基近 3 日持续净流入，呈指数维稳与结构分化格局。"}
            if tot_3d > 50
            else {"headline": "偏冷磨底 × 存量博弈", "action": "宽度偏低且宽基资金未现趋势性放量流入，维持防守仓位与交易纪律。"}
        )
    if ma60 >= 80.0:
        return {"headline": "过热警戒 × 防拥挤踩踏", "action": "超过 80% 个股站上 MA60，短期情绪高度拥挤；配合过热哨兵分批兑现利润。"}
    return {"headline": "中性震荡 × 观察资金主线", "action": "市场宽度未达极值，重点跟踪出现 2σ/3σ 异常申赎的宽基风格切换。"}


# ─────────────────────────── 3. 瑞士网格视觉 & 响应式公网单页 ───────────────────────────
def build_breadth_svg(breadth_hist: List[dict], width: int, height: int) -> str:
    pad_l, pad_r, pad_t, pad_b = 54, 30, 24, 34
    pw, ph = width - pad_l - pad_r, height - pad_t - pad_b
    n = len(breadth_hist)
    if n < 2:
        return ""
    sx = lambda i: pad_l + (i / (n - 1)) * pw
    sy = lambda v: pad_t + ph * (1.0 - max(0.0, min(100.0, float(v))) / 100.0)
    pts20 = " ".join(f"{sx(i):.1f},{sy(r['pct_ma20']):.1f}" for i, r in enumerate(breadth_hist))
    pts60 = " ".join(f"{sx(i):.1f},{sy(r['pct_ma60']):.1f}" for i, r in enumerate(breadth_hist))
    pts250 = " ".join(f"{sx(i):.1f},{sy(r['pct_ma250']):.1f}" for i, r in enumerate(breadth_hist))
    y100, y80, y50, y15, y0 = sy(100), sy(80), sy(50), sy(15), sy(0)
    ticks = "".join(
        f'<line x1="{sx(idx):.1f}" y1="{y0:.1f}" x2="{sx(idx):.1f}" y2="{y0+6:.1f}" stroke="#111215" stroke-width="1.5"/>'
        f'<text x="{sx(idx):.1f}" y="{y0+22:.1f}" text-anchor="middle" font-family="SF Mono, DejaVu Sans Mono, monospace" font-size="12" fill="#4A505C">{fmt_date_short(breadth_hist[idx]["date"])}</text>'
        for idx in sorted({0, n // 4, n // 2, (3 * n) // 4, n - 1})
    )
    lx, ly20, ly60 = sx(n - 1), sy(breadth_hist[-1]["pct_ma20"]), sy(breadth_hist[-1]["pct_ma60"])
    area60 = f"{sx(0):.1f},{y0:.1f} {pts60} {lx:.1f},{y0:.1f}"
    ff_zh = "PingFang SC, Noto Sans CJK SC, Noto Sans SC, sans-serif"
    ff_m = "SF Mono, DejaVu Sans Mono, monospace"
    return f"""<svg width="{width}" height="{height}" viewBox="0 0 {width} {height}" xmlns="http://www.w3.org/2000/svg">
      <rect x="{pad_l}" y="{pad_t}" width="{pw}" height="{ph}" fill="#ECEEF2"/>
      <rect x="{pad_l}" y="{y100:.1f}" width="{pw}" height="{y80-y100:.1f}" fill="#D92B04" fill-opacity="0.09"/>
      <rect x="{pad_l}" y="{y15:.1f}" width="{pw}" height="{y0-y15:.1f}" fill="#FF4D00" fill-opacity="0.13"/>
      <line x1="{pad_l}" y1="{y80:.1f}" x2="{pad_l+pw}" y2="{y80:.1f}" stroke="#D92B04" stroke-width="1.2" stroke-dasharray="4 4"/>
      <line x1="{pad_l}" y1="{y50:.1f}" x2="{pad_l+pw}" y2="{y50:.1f}" stroke="#B8BEC9" stroke-width="1" stroke-dasharray="3 3"/>
      <line x1="{pad_l}" y1="{y15:.1f}" x2="{pad_l+pw}" y2="{y15:.1f}" stroke="#FF4D00" stroke-width="1.5" stroke-dasharray="5 3"/>
      <text x="{pad_l-8}" y="{y100+4:.1f}" text-anchor="end" font-family="{ff_m}" font-size="11" fill="#4A505C">100%</text>
      <text x="{pad_l-8}" y="{y80+4:.1f}" text-anchor="end" font-family="{ff_m}" font-size="11" font-weight="700" fill="#D92B04">80%</text>
      <text x="{pad_l-8}" y="{y50+4:.1f}" text-anchor="end" font-family="{ff_m}" font-size="11" fill="#4A505C">50%</text>
      <text x="{pad_l-8}" y="{y15+4:.1f}" text-anchor="end" font-family="{ff_m}" font-size="11" font-weight="700" fill="#FF4D00">15%</text>
      <text x="{pad_l-8}" y="{y0+4:.1f}" text-anchor="end" font-family="{ff_m}" font-size="11" fill="#4A505C">0%</text>
      <text x="{pad_l+8}" y="{y80-6:.1f}" font-family="{ff_zh}" font-size="11" font-weight="700" fill="#D92B04">过热警戒区 (&gt;80%)</text>
      <text x="{pad_l+8}" y="{y0-6:.1f}" font-family="{ff_zh}" font-size="11" font-weight="700" fill="#FF4D00">冰点极冷区 (&lt;15%)</text>
      <polygon points="{area60}" fill="#111215" fill-opacity="0.06"/>
      <polyline points="{pts250}" fill="none" stroke="#8C95A6" stroke-width="1.6" stroke-dasharray="3 3"/>
      <polyline points="{pts20}" fill="none" stroke="#0047FF" stroke-width="2.2"/>
      <polyline points="{pts60}" fill="none" stroke="#111215" stroke-width="3.2"/>
      <circle cx="{lx:.1f}" cy="{ly20:.1f}" r="4.5" fill="#0047FF" stroke="#F4F5F7" stroke-width="1.5"/>
      <circle cx="{lx:.1f}" cy="{ly60:.1f}" r="5.5" fill="#FF4D00" stroke="#111215" stroke-width="2"/>
      <rect x="{pad_l}" y="{pad_t}" width="{pw}" height="{ph}" fill="none" stroke="#111215" stroke-width="2"/>
      {ticks}
    </svg>"""


def z_colors(z: float) -> Tuple[str, str, str]:
    if z >= 3.0:
        return "#FF4D00", "#FF4D00", "#FFFFFF"
    if z <= -3.0:
        return "#D92B04", "#D92B04", "#FFFFFF"
    if z >= 2.0:
        return "#0047FF", "#0047FF", "#FFFFFF"
    if z <= -2.0:
        return "#111215", "#111215", "#FFFFFF"
    if z >= 0:
        return "#006B54", "#E3E6EC", "#111215"
    return "#707887", "#E3E6EC", "#111215"


def build_z_rows(by_index: List[dict], compact: bool = False) -> str:
    rows = []
    for item in by_index:
        z = item["z_score"] if item["z_score"] is not None else 0.0
        zc = max(-4.0, min(4.0, z))
        ph = abs(zc) / 4.0 * 50.0
        bc, bg, fg = z_colors(z)
        bs = f"left:50%;width:{ph:.1f}%;background:{bc};" if zc >= 0 else f"left:{50.0-ph:.1f}%;width:{ph:.1f}%;background:{bc};"
        st = item["streak_days"]
        st_txt = f"连入{st}日" if st > 0 else (f"连出{abs(st)}日" if st < 0 else "持平")
        st_cls = "st-pos" if st >= 3 else ("st-neg" if st <= -3 else "st-neu")
        rh, fs = ("46px", "14px") if compact else ("52px", "16px")
        rows.append(f"""<div class="z-row" style="height:{rh};font-size:{fs};">
          <div class="z-idx"><span class="z-name">{item['index_name']}</span><span class="z-aum">{item['aum_yi']:.0f}亿</span></div>
          <div class="z-bar-wrap"><div class="z-guide" style="left:12.5%"></div><div class="z-guide" style="left:25%"></div><div class="z-zero"></div><div class="z-guide" style="left:75%"></div><div class="z-guide" style="left:87.5%"></div><div class="z-bar" style="{bs}"></div></div>
          <div class="z-badge" style="background:{bg};color:{fg};">{z:+.2f}σ</div>
          <div class="z-num {'pos' if item['flow_1d_yi']>0 else 'neg'}">{fmt_signed(item['flow_1d_yi'],'亿',1)}</div>
          <div class="z-num {'pos' if item['flow_3d_yi']>0 else 'neg'}">{fmt_signed(item['flow_3d_yi'],'亿',1)}</div>
          <div class="z-streak {st_cls}">{st_txt}</div>
        </div>""")
    return "\n".join(rows)


def build_vertical_html(latest: dict, history: dict) -> str:
    b, ef, v, reg = latest["breadth"], latest["etf_flow"], latest["verdict"], latest["breadth"]["regime"]
    accent = "#FF4D00" if reg["code"] in ("FREEZE", "OVERHEAT") else "#0047FF"
    svg = build_breadth_svg(history["breadth_60d"], width=1012, height=285)
    z_rows = build_z_rows(ef["by_index"], compact=False)
    tot_z = f"{ef['total_z_score']:+.2f}σ" if ef["total_z_score"] is not None else "N/A"
    return f"""<!DOCTYPE html><html lang="zh-CN"><head><meta charset="UTF-8"/><style>
  * {{ box-sizing:border-box; margin:0; padding:0; border-radius:0 !important; }}
  body {{ width:1242px; height:1660px; overflow:hidden; background:#F4F5F7; color:#111215;
          font-family:'PingFang SC','Noto Sans CJK SC','Noto Sans SC','Hiragino Sans GB',sans-serif; position:relative; }}
  .mono {{ font-family:'SF Mono','DejaVu Sans Mono','Menlo',monospace; }}
  .rail-v-l {{ position:absolute; left:72px; top:0; bottom:0; width:1.5px; background:#D0D4DC; }}
  .rail-v-r {{ position:absolute; left:1170px; top:0; bottom:0; width:1.5px; background:#D0D4DC; }}
  .rail-h-t {{ position:absolute; top:108px; left:0; right:0; height:1.5px; background:#D0D4DC; }}
  .rail-h-b {{ position:absolute; top:1522px; left:0; right:0; height:1.5px; background:#D0D4DC; }}
  .cross {{ position:absolute; font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:22px; font-weight:700; transform:translate(-50%,-50%); }}
  .topbar {{ position:absolute; top:0; left:72px; width:1098px; height:108px; display:flex; justify-content:space-between; align-items:center; padding:0 24px; }}
  .brand-left {{ font-size:26px; font-weight:900; letter-spacing:2px; display:flex; align-items:center; gap:14px; }}
  .brand-pill {{ background:#111215; color:#F4F5F7; font-size:14px; padding:5px 10px; font-weight:700; }}
  .brand-right {{ font-size:18px; font-weight:700; color:#4A505C; }}
  .main {{ position:absolute; top:108px; left:72px; width:1098px; height:1414px; padding:26px 24px 20px 24px; display:flex; flex-direction:column; gap:20px; }}
  .hero {{ display:flex; justify-content:space-between; align-items:stretch; border-bottom:3px solid #111215; padding-bottom:18px; }}
  .hero-title {{ font-size:56px; font-weight:900; line-height:1.05; }}
  .hero-sub {{ margin-top:10px; font-size:18px; color:#4A505C; font-weight:600; }}
  .regime-box {{ min-width:260px; border:3px solid #111215; background:{accent}; color:#FFF; padding:12px 20px; display:flex; flex-direction:column; justify-content:center; align-items:flex-end; }}
  .regime-code {{ font-size:14px; letter-spacing:2px; opacity:0.9; font-weight:700; }}
  .regime-zone {{ font-size:36px; font-weight:900; margin-top:4px; }}
  .kpi-grid {{ display:grid; grid-template-columns:repeat(3,1fr); gap:16px; }}
  .kpi-card {{ border:3px solid #111215; background:#F4F5F7; padding:14px 18px; }}
  .kpi-card.dark {{ background:#111215; color:#F4F5F7; }}
  .kpi-lbl {{ font-size:14px; font-weight:700; color:#525866; }} .kpi-card.dark .kpi-lbl {{ color:#A6AEBC; }}
  .kpi-val {{ font-size:44px; font-weight:900; line-height:1.1; margin:6px 0; }} .kpi-val.accent {{ color:{accent}; }}
  .kpi-sub {{ font-size:14px; color:#4A505C; font-weight:600; }} .kpi-card.dark .kpi-sub {{ color:#D0D4DC; }}
  .panel {{ border:3px solid #111215; background:#F4F5F7; }}
  .panel-hd {{ background:#111215; color:#F4F5F7; padding:9px 16px; display:flex; justify-content:space-between; align-items:center; font-size:15px; font-weight:800; }}
  .legend {{ display:flex; gap:16px; font-size:13px; font-weight:600; }}
  .lg-item {{ display:flex; align-items:center; gap:6px; }} .lg-swatch {{ width:14px; height:4px; display:inline-block; }}
  .panel-bd {{ padding:12px 14px 10px 14px; }}
  .z-head {{ display:grid; grid-template-columns:150px 1fr 94px 96px 96px 86px; gap:10px; padding:0 4px 8px 4px; border-bottom:2px solid #111215; font-size:13px; font-weight:800; color:#4A505C; align-items:center; }}
  .z-head div:nth-child(n+3) {{ text-align:right; }} .z-head div:nth-child(3) {{ text-align:center; }}
  .z-row {{ display:grid; grid-template-columns:150px 1fr 94px 96px 96px 86px; gap:10px; align-items:center; padding:0 4px; border-bottom:1px solid #D0D4DC; }}
  .z-row:last-child {{ border-bottom:none; }}
  .z-idx {{ display:flex; justify-content:space-between; align-items:baseline; }} .z-name {{ font-weight:800; }} .z-aum {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:12px; color:#6B7280; }}
  .z-bar-wrap {{ position:relative; height:22px; background:#E7E9EE; border:1.5px solid #111215; }}
  .z-zero {{ position:absolute; left:50%; top:0; bottom:0; width:2px; background:#111215; z-index:2; }}
  .z-guide {{ position:absolute; top:0; bottom:0; width:1px; border-left:1px dashed #9AA1AE; z-index:1; }}
  .z-bar {{ position:absolute; top:2px; bottom:2px; z-index:3; }}
  .z-badge {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:14px; font-weight:800; text-align:center; padding:4px 6px; border:1.5px solid #111215; }}
  .z-num {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-weight:700; text-align:right; }}
  .z-num.pos {{ color:#006B54; }} .z-num.neg {{ color:#D92B04; }}
  .z-streak {{ font-size:13px; font-weight:700; text-align:right; padding:3px 6px; }}
  .st-pos {{ color:#006B54; background:rgba(0,107,84,0.12); }} .st-neg {{ color:#D92B04; background:rgba(217,43,4,0.10); }} .st-neu {{ color:#4A505C; }}
  .verdict {{ border:3px solid #111215; background:#FFF; padding:14px 18px; border-left:12px solid {accent}; }}
  .v-head {{ font-size:20px; font-weight:900; margin-bottom:6px; display:flex; justify-content:space-between; }}
  .v-tag {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:13px; color:{accent}; }}
  .v-body {{ font-size:16px; line-height:1.55; color:#22252A; }}
  .footer {{ position:absolute; top:1522px; left:72px; width:1098px; height:138px; padding:20px 24px; display:flex; justify-content:space-between; align-items:center; }}
  .f-src {{ font-size:13px; color:#525866; line-height:1.6; max-width:780px; }}
  .f-logo {{ font-size:24px; font-weight:900; letter-spacing:2px; text-align:right; }} .f-sub {{ font-size:12px; color:#6B7280; margin-top:4px; text-align:right; }}
</style></head><body>
  <div class="rail-v-l"></div><div class="rail-v-r"></div><div class="rail-h-t"></div><div class="rail-h-b"></div>
  <div class="cross" style="left:72px;top:108px;">+</div><div class="cross" style="left:1170px;top:108px;">+</div>
  <div class="cross" style="left:72px;top:1522px;">+</div><div class="cross" style="left:1170px;top:1522px;">+</div>
  <div class="topbar">
    <div class="brand-left"><span>随墨录</span><span class="brand-pill mono">DATA LAB // 01</span></div>
    <div class="brand-right mono">AS OF {latest['as_of_date']} · T+0 CLOSE</div>
  </div>
  <div class="main">
    <div class="hero">
      <div><div class="hero-title">A股市场温度计</div><div class="hero-sub">全市场技术宽度 ({b['total_stocks']:,}只A股) × 7大宽基ETF异常申赎雷达 (Z-score 60D)</div></div>
      <div class="regime-box"><div class="regime-code mono">STATUS // {reg['code']}</div><div class="regime-zone">{reg['zone']}</div></div>
    </div>
    <div class="kpi-grid">
      <div class="kpi-card"><div class="kpi-lbl mono">01 // 站上 MA60 占比</div><div class="kpi-val mono accent">{b['pct_ma60']:.2f}%</div><div class="kpi-sub">较上日 {fmt_signed(b['pct_ma60_chg'],'pp',2)} · 2年分位 <strong class="mono">{b['pct_ma60_rank_2y']:.1f}%</strong></div></div>
      <div class="kpi-card"><div class="kpi-lbl mono">02 // 站上 MA20 占比</div><div class="kpi-val mono">{b['pct_ma20']:.2f}%</div><div class="kpi-sub">较上日 {fmt_signed(b['pct_ma20_chg'],'pp',2)} · 当日上涨 <strong class="mono">{b['pct_up']:.1f}%</strong></div></div>
      <div class="kpi-card dark"><div class="kpi-lbl mono">03 // 7大宽基ETF净申赎</div><div class="kpi-val mono" style="color:{'#FF4D00' if ef['total_flow_1d_yi']>=0 else '#70B0FF'}">{fmt_signed(ef['total_flow_1d_yi'],'亿',1)}</div><div class="kpi-sub">Z值 <strong class="mono">{tot_z}</strong> · 3日累计 <strong class="mono">{fmt_signed(ef['total_flow_3d_yi'],'亿',1)}</strong></div></div>
    </div>
    <div class="panel">
      <div class="panel-hd">
        <span>A // 全市场技术面宽度 60 日轨迹（防地板割肉 · 防顶部踩踏）</span>
        <div class="legend"><span class="lg-item"><i class="lg-swatch" style="background:#FFF;"></i>MA60 ({b['pct_ma60']:.1f}%)</span><span class="lg-item"><i class="lg-swatch" style="background:#5A8BFF;"></i>MA20 ({b['pct_ma20']:.1f}%)</span><span class="lg-item"><i class="lg-swatch" style="background:#8C95A6;"></i>MA250 ({b['pct_ma250']:.1f}%)</span></div>
      </div>
      <div class="panel-bd">{svg}</div>
    </div>
    <div class="panel">
      <div class="panel-hd"><span>B // 宽基 ETF 异常申赎雷达（60日稳健 Z-score · 虚线=±2σ / ±3σ）</span><span class="mono" style="font-size:13px;color:#D0D4DC;">覆盖规模 {ef['total_aum_yi']:,.0f} 亿元</span></div>
      <div class="panel-bd" style="padding-top:10px;">
        <div class="z-head"><div>宽基 / 规模</div><div style="text-align:center;">-4σ ← 净赎回 | 净申购 → +4σ</div><div>Z-score</div><div>当日净额</div><div>近3日累计</div><div>持续性</div></div>
        {z_rows}
      </div>
    </div>
    <div class="verdict"><div class="v-head"><span>■ 白盒诊断：{v['headline']}</span><span class="v-tag">WHITE-BOX SIGNAL</span></div><div class="v-body">{v['action']}</div></div>
  </div>
  <div class="footer">
    <div class="f-src"><strong>DATA SOURCE：</strong>全市场复权日线库（{b['total_stocks']:,}只A股，MA250当前 {b['pct_ma250']:.2f}%）；宽基ETF净申赎取自上交所官方日份额 × 日收盘价（13只旗舰ETF，含拆分防护，60日稳健Z值[Median+MAD]）。<br/><strong>DISCLAIMER：</strong>本表为客观市场状态温度计，不构成任何具体投资建议。</div>
    <div><div class="f-logo">SUIMOLU</div><div class="f-sub mono">INKELSE // CLOUD AUTO</div></div>
  </div>
</body></html>"""


def build_horizontal_html(latest: dict, history: dict) -> str:
    b, ef, v, reg = latest["breadth"], latest["etf_flow"], latest["verdict"], latest["breadth"]["regime"]
    accent = "#FF4D00" if reg["code"] in ("FREEZE", "OVERHEAT") else "#0047FF"
    svg = build_breadth_svg(history["breadth_60d"], width=676, height=340)
    z_rows = build_z_rows(ef["by_index"], compact=True)
    tot_z = f"{ef['total_z_score']:+.2f}σ" if ef["total_z_score"] is not None else "N/A"
    return f"""<!DOCTYPE html><html lang="zh-CN"><head><meta charset="UTF-8"/><style>
  * {{ box-sizing:border-box; margin:0; padding:0; border-radius:0 !important; }}
  body {{ width:1600px; height:960px; overflow:hidden; background:#F4F5F7; color:#111215;
          font-family:'PingFang SC','Noto Sans CJK SC','Noto Sans SC',sans-serif; padding:36px 44px 28px 44px; display:flex; flex-direction:column; gap:18px; }}
  .mono {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; }}
  .hd {{ display:flex; justify-content:space-between; align-items:flex-end; border-bottom:3px solid #111215; padding-bottom:14px; }}
  .pill {{ background:#111215; color:#F4F5F7; font-size:13px; padding:4px 10px; font-weight:800; }}
  .title {{ font-size:40px; font-weight:900; margin-left:14px; }} .sub {{ font-size:15px; color:#4A505C; font-weight:600; margin-left:14px; }}
  .stamp {{ background:{accent}; color:#FFF; border:3px solid #111215; padding:6px 18px; font-size:22px; font-weight:900; }}
  .kpis {{ display:grid; grid-template-columns:repeat(4,1fr); gap:14px; }}
  .kpi {{ border:3px solid #111215; padding:12px 16px; background:#F4F5F7; }} .kpi.dark {{ background:#111215; color:#F4F5F7; }}
  .kl {{ font-size:13px; font-weight:700; color:#525866; }} .kpi.dark .kl {{ color:#A6AEBC; }}
  .kv {{ font-size:36px; font-weight:900; margin:4px 0; }}
  .ks {{ font-size:13px; color:#4A505C; font-weight:600; }} .kpi.dark .ks {{ color:#D0D4DC; }}
  .cols {{ display:grid; grid-template-columns:710px 1fr; gap:18px; flex:1; }}
  .panel {{ border:3px solid #111215; background:#F4F5F7; display:flex; flex-direction:column; }}
  .phd {{ background:#111215; color:#F4F5F7; padding:8px 14px; font-size:14px; font-weight:800; display:flex; justify-content:space-between; }}
  .pbd {{ padding:10px 14px; flex:1; }}
  .verdict {{ border:3px solid #111215; border-left:10px solid {accent}; background:#FFF; padding:12px 16px; margin-top:14px; }}
  .z-head {{ display:grid; grid-template-columns:136px 1fr 84px 84px 84px 76px; gap:8px; padding:0 2px 6px 2px; border-bottom:2px solid #111215; font-size:12px; font-weight:800; color:#4A505C; align-items:center; }}
  .z-head div:nth-child(n+3) {{ text-align:right; }} .z-head div:nth-child(3) {{ text-align:center; }}
  .z-row {{ display:grid; grid-template-columns:136px 1fr 84px 84px 84px 76px; gap:8px; align-items:center; border-bottom:1px solid #D0D4DC; }}
  .z-row:last-child {{ border-bottom:none; }}
  .z-idx {{ display:flex; justify-content:space-between; align-items:baseline; }} .z-name {{ font-weight:800; }} .z-aum {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:11px; color:#6B7280; }}
  .z-bar-wrap {{ position:relative; height:20px; background:#E7E9EE; border:1.5px solid #111215; }}
  .z-zero {{ position:absolute; left:50%; top:0; bottom:0; width:2px; background:#111215; z-index:2; }}
  .z-guide {{ position:absolute; top:0; bottom:0; width:1px; border-left:1px dashed #9AA1AE; z-index:1; }}
  .z-bar {{ position:absolute; top:2px; bottom:2px; z-index:3; }}
  .z-badge {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-size:13px; font-weight:800; text-align:center; padding:3px 4px; border:1.5px solid #111215; }}
  .z-num {{ font-family:'SF Mono','DejaVu Sans Mono',monospace; font-weight:700; text-align:right; }} .z-num.pos {{ color:#006B54; }} .z-num.neg {{ color:#D92B04; }}
  .z-streak {{ font-size:12px; font-weight:700; text-align:right; padding:2px 5px; }}
  .st-pos {{ color:#006B54; background:rgba(0,107,84,0.12); }} .st-neg {{ color:#D92B04; background:rgba(217,43,4,0.10); }} .st-neu {{ color:#4A505C; }}
  .ft {{ display:flex; justify-content:space-between; font-size:12px; color:#525866; border-top:1.5px solid #D0D4DC; padding-top:8px; }}
</style></head><body>
  <div class="hd">
    <div style="display:flex;align-items:baseline;"><span class="pill mono">随墨录 // DATA LAB 01</span><span class="title">A股市场温度计</span><span class="sub">全市场技术宽度 × 宽基ETF异常申赎雷达</span></div>
    <div style="display:flex;align-items:center;gap:16px;"><span class="mono" style="font-weight:700;color:#4A505C;">AS OF {latest['as_of_date']}</span><span class="stamp">{reg['zone']}</span></div>
  </div>
  <div class="kpis">
    <div class="kpi"><div class="kl mono">MA60 站上占比</div><div class="kv mono" style="color:{accent}">{b['pct_ma60']:.2f}%</div><div class="ks">2年分位 {b['pct_ma60_rank_2y']:.1f}% · 日变 {fmt_signed(b['pct_ma60_chg'],'pp',2)}</div></div>
    <div class="kpi"><div class="kl mono">MA20 站上占比</div><div class="kv mono">{b['pct_ma20']:.2f}%</div><div class="ks">2年分位 {b['pct_ma20_rank_2y']:.1f}% · 当日上涨 {b['pct_up']:.1f}%</div></div>
    <div class="kpi"><div class="kl mono">MA250 站上占比</div><div class="kv mono">{b['pct_ma250']:.2f}%</div><div class="ks">2年分位 {b['pct_ma250_rank_2y']:.1f}% · 样本 {b['total_stocks']:,} 只</div></div>
    <div class="kpi dark"><div class="kl mono">7大宽基ETF 净申赎</div><div class="kv mono" style="color:{'#FF4D00' if ef['total_flow_1d_yi']>=0 else '#70B0FF'}">{fmt_signed(ef['total_flow_1d_yi'],'亿',1)}</div><div class="ks">Z值 {tot_z} · 3日 {fmt_signed(ef['total_flow_3d_yi'],'亿',1)} · 5日 {fmt_signed(ef['total_flow_5d_yi'],'亿',1)}</div></div>
  </div>
  <div class="cols">
    <div>
      <div class="panel"><div class="phd"><span>A // 全市场技术面宽度 60 日轨迹</span><span class="mono" style="font-size:12px;">■ MA60 &nbsp; <span style="color:#6B9BFF;">■ MA20</span> &nbsp; <span style="color:#9AA1AE;">-- MA250</span></span></div><div class="pbd">{svg}</div></div>
      <div class="verdict"><div style="font-size:17px;font-weight:900;margin-bottom:4px;">■ 白盒诊断：{v['headline']}</div><div style="font-size:14px;line-height:1.5;">{v['action']}</div></div>
    </div>
    <div class="panel">
      <div class="phd"><span>B // 宽基 ETF 异常申赎雷达（60日稳健 Z-score [MAD]）</span><span class="mono" style="font-size:12px;">13只旗舰 · 规模 {ef['total_aum_yi']:,.0f} 亿</span></div>
      <div class="pbd" style="display:flex;flex-direction:column;justify-content:space-between;">
        <div><div class="z-head"><div>宽基 / 规模</div><div style="text-align:center;">-4σ ← 赎回 | 申购 → +4σ</div><div>Z-score</div><div>当日净额</div><div>近3日</div><div>持续性</div></div>{z_rows}</div>
        <div style="margin-top:10px;padding:10px 12px;background:#E7E9EE;border-left:4px solid #111215;font-size:12.5px;color:#333842;line-height:1.5;"><strong>读图纪律：</strong>单日突破 <strong>±3σ</strong> 仅标记异常脉冲（急跌日可能含期现套利/做市商被动申购），必须叠加右侧<strong>「近3日累计」</strong>与<strong>「持续性」</strong>交叉验证。</div>
      </div>
    </div>
  </div>
  <div class="ft"><span>数据源：全市场复权库（{b['total_stocks']:,}只）· 上交所官方每日ETF份额 · 日收盘价 ｜ 仅作客观状态监测，不构成投资建议</span><span class="mono" style="font-weight:800;color:#111215;">SUIMOLU // INKELSE CLOUD</span></div>
</body></html>"""


def build_responsive_index_html(latest: dict, history: dict, archive_dates: List[str]) -> str:
    d, b, ef, v, reg = latest["as_of_date"], latest["breadth"], latest["etf_flow"], latest["verdict"], latest["breadth"]["regime"]
    accent = "#FF4D00" if reg["code"] in ("FREEZE", "OVERHEAT") else "#0047FF"
    svg = build_breadth_svg(history["breadth_60d"], width=860, height=280)
    tot_z = f"{ef['total_z_score']:+.2f}σ" if ef["total_z_score"] is not None else "N/A"
    etf_rows = []
    for item in ef["by_index"]:
        z = item["z_score"] if item["z_score"] is not None else 0.0
        zc = max(-4.0, min(4.0, z))
        ph = abs(zc) / 4.0 * 50.0
        bc, bg, fg = z_colors(z)
        bs = f"left:50%;width:{ph:.1f}%;background:{bc};" if zc >= 0 else f"left:{50.0-ph:.1f}%;width:{ph:.1f}%;background:{bc};"
        st = item["streak_days"]
        st_txt = f"连入{st}日" if st > 0 else (f"连出{abs(st)}日" if st < 0 else "持平")
        etf_rows.append(f"""<tr>
          <td class="td-idx"><strong>{item['index_name']}</strong><span class="sub-aum mono">{item['aum_yi']:.0f}亿</span></td>
          <td class="td-bar"><div class="bar-wrap"><div class="zero"></div><div class="bar" style="{bs}"></div></div></td>
          <td class="td-z"><span class="z-pill mono" style="background:{bg};color:{fg};">{z:+.2f}σ</span></td>
          <td class="mono num {'pos' if item['flow_1d_yi']>0 else 'neg'}">{fmt_signed(item['flow_1d_yi'],'亿',1)}</td>
          <td class="mono num {'pos' if item['flow_3d_yi']>0 else 'neg'}">{fmt_signed(item['flow_3d_yi'],'亿',1)}</td>
          <td class="td-st">{st_txt}</td></tr>""")
    arch_links = " ".join(f'<a class="arch-chip mono" href="cards/{ad}.png" target="_blank">{ad}</a>' for ad in archive_dates[:14])
    return f"""<!DOCTYPE html><html lang="zh-CN"><head><meta charset="UTF-8"/><meta name="viewport" content="width=device-width,initial-scale=1.0"/>
<title>随墨录 · A股市场温度计（{d}）</title><style>
  * {{ box-sizing:border-box; margin:0; padding:0; border-radius:0 !important; }}
  body {{ background:#F4F5F7; color:#111215; font-family:-apple-system,BlinkMacSystemFont,'PingFang SC','Noto Sans CJK SC',sans-serif; line-height:1.55; padding:16px 12px 48px 12px; }}
  .mono {{ font-family:'SF Mono',Menlo,Consolas,monospace; }}
  .wrap {{ max-width:960px; margin:0 auto; display:flex; flex-direction:column; gap:18px; }}
  .topbar {{ display:flex; justify-content:space-between; align-items:center; flex-wrap:wrap; gap:10px; border-bottom:3px solid #111215; padding-bottom:12px; }}
  .brand {{ display:flex; align-items:center; gap:10px; font-size:22px; font-weight:900; }}
  .pill {{ background:#111215; color:#F4F5F7; font-size:12px; padding:4px 8px; font-weight:800; }}
  .meta {{ font-size:13px; font-weight:700; color:#4A505C; }}
  .hero {{ display:flex; justify-content:space-between; align-items:stretch; flex-wrap:wrap; gap:14px; }}
  .hero h1 {{ font-size:clamp(28px,5vw,44px); font-weight:900; line-height:1.1; }} .hero-sub {{ font-size:14px; color:#4A505C; margin-top:6px; font-weight:600; }}
  .stamp {{ background:{accent}; color:#FFF; border:3px solid #111215; padding:10px 18px; display:flex; flex-direction:column; justify-content:center; }}
  .stamp-c {{ font-size:11px; letter-spacing:1.5px; opacity:0.9; font-weight:700; }} .stamp-z {{ font-size:24px; font-weight:900; }}
  .kpis {{ display:grid; grid-template-columns:repeat(4,1fr); gap:12px; }}
  @media (max-width:720px) {{ .kpis {{ grid-template-columns:repeat(2,1fr); }} }}
  .kpi {{ border:2.5px solid #111215; background:#FFF; padding:12px 14px; }} .kpi.dark {{ background:#111215; color:#F4F5F7; }}
  .kl {{ font-size:12px; font-weight:700; color:#525866; }} .kpi.dark .kl {{ color:#A6AEBC; }}
  .kv {{ font-size:clamp(24px,4vw,34px); font-weight:900; margin:4px 0; }} .ks {{ font-size:12px; color:#4A505C; font-weight:600; }} .kpi.dark .ks {{ color:#D0D4DC; }}
  .verdict {{ border:2.5px solid #111215; border-left:10px solid {accent}; background:#FFF; padding:14px 16px; }}
  .panel {{ border:2.5px solid #111215; background:#FFF; }}
  .phd {{ background:#111215; color:#F4F5F7; padding:9px 14px; display:flex; justify-content:space-between; flex-wrap:wrap; gap:6px; font-size:13.5px; font-weight:800; }}
  .pbd {{ padding:12px; overflow-x:auto; }} .svg-wrap svg {{ width:100%; height:auto; display:block; }}
  table {{ width:100%; border-collapse:collapse; min-width:580px; font-size:13.5px; }}
  th {{ text-align:left; padding:8px 6px; border-bottom:2px solid #111215; font-size:12px; color:#4A505C; }}
  td {{ padding:10px 6px; border-bottom:1px solid #E2E5EC; vertical-align:middle; }} tr:last-child td {{ border-bottom:none; }}
  .td-idx {{ white-space:nowrap; }} .sub-aum {{ display:block; font-size:11px; color:#6B7280; }}
  .td-bar {{ width:28%; }} .bar-wrap {{ position:relative; height:18px; background:#E7E9EE; border:1.5px solid #111215; }}
  .zero {{ position:absolute; left:50%; top:0; bottom:0; width:2px; background:#111215; }} .bar {{ position:absolute; top:2px; bottom:2px; }}
  .td-z {{ text-align:center; }} .z-pill {{ display:inline-block; padding:3px 7px; border:1.5px solid #111215; font-weight:800; font-size:12.5px; }}
  .num {{ text-align:right; font-weight:700; white-space:nowrap; }} .pos {{ color:#006B54; }} .neg {{ color:#D92B04; }}
  .td-st {{ text-align:right; font-size:12.5px; font-weight:700; white-space:nowrap; }}
  .actions {{ display:flex; gap:10px; flex-wrap:wrap; margin-bottom:14px; }}
  .btn {{ display:inline-block; text-decoration:none; font-weight:800; font-size:14px; padding:10px 16px; border:2.5px solid #111215; background:#111215; color:#FFF; }}
  .btn.sec {{ background:#FFF; color:#111215; }}
  .card-preview img {{ width:100%; max-width:560px; display:block; margin:0 auto; border:2.5px solid #111215; }}
  .arch-wrap {{ display:flex; flex-wrap:wrap; gap:8px; }}
  .arch-chip {{ text-decoration:none; color:#111215; background:#F4F5F7; border:1.5px solid #111215; padding:5px 10px; font-size:12px; font-weight:700; }}
  .footer {{ border-top:2px solid #111215; padding-top:14px; font-size:12px; color:#525866; display:flex; justify-content:space-between; flex-wrap:wrap; gap:10px; }}
</style></head><body><div class="wrap">
  <div class="topbar"><div class="brand"><span>随墨录</span><span class="pill mono">DATA LAB // 01</span></div><div class="meta mono">CLOUD AUTO · AS OF {d}</div></div>
  <div class="hero"><div><h1>A股市场温度计</h1><div class="hero-sub">全市场 {b['total_stocks']:,} 只 A 股技术宽度 × 上交所 7 大宽基旗舰 ETF 异常申赎（60日稳健 Z-score）</div></div><div class="stamp"><div class="stamp-c mono">STATUS // {reg['code']}</div><div class="stamp-z">{reg['zone']}</div></div></div>
  <div class="kpis">
    <div class="kpi"><div class="kl mono">MA60 站上占比</div><div class="kv mono" style="color:{accent};">{b['pct_ma60']:.2f}%</div><div class="ks">2年分位 {b['pct_ma60_rank_2y']:.1f}% · 日变 {fmt_signed(b['pct_ma60_chg'],'pp',2)}</div></div>
    <div class="kpi"><div class="kl mono">MA20 站上占比</div><div class="kv mono">{b['pct_ma20']:.2f}%</div><div class="ks">2年分位 {b['pct_ma20_rank_2y']:.1f}% · 上涨 {b['pct_up']:.1f}%</div></div>
    <div class="kpi"><div class="kl mono">MA250 站上占比</div><div class="kv mono">{b['pct_ma250']:.2f}%</div><div class="ks">2年分位 {b['pct_ma250_rank_2y']:.1f}%</div></div>
    <div class="kpi dark"><div class="kl mono">7大宽基ETF净申赎</div><div class="kv mono" style="color:{'#FF4D00' if ef['total_flow_1d_yi']>=0 else '#70B0FF'};">{fmt_signed(ef['total_flow_1d_yi'],'亿',1)}</div><div class="ks">Z值 {tot_z} · 3日 {fmt_signed(ef['total_flow_3d_yi'],'亿',1)}</div></div>
  </div>
  <div class="verdict"><div style="font-size:16px;font-weight:900;margin-bottom:4px;">■ 白盒诊断：{v['headline']}</div><div style="font-size:14px;">{v['action']}</div></div>
  <div class="panel"><div class="phd"><span>A // 全市场技术面宽度 60 日轨迹</span><span class="mono">MA60 / MA20 / MA250</span></div><div class="pbd svg-wrap">{svg}</div></div>
  <div class="panel"><div class="phd"><span>B // 宽基 ETF 异常申赎雷达（60日稳健 Z-score [Median+MAD]）</span><span class="mono">规模 {ef['total_aum_yi']:,.0f} 亿元</span></div><div class="pbd"><table><thead><tr><th>宽基 / 规模</th><th>-4σ ← 净赎回 | 净申购 → +4σ</th><th style="text-align:center;">稳健Z值</th><th style="text-align:right;">当日净额</th><th style="text-align:right;">近3日</th><th style="text-align:right;">持续性</th></tr></thead><tbody>{''.join(etf_rows)}</tbody></table></div></div>
  <div class="panel"><div class="phd"><span>C // 今日一页高清长图（手机长按保存 / 转发）</span><span class="mono">1242 × 1660 PNG</span></div><div class="pbd card-preview"><div class="actions"><a class="btn" href="cards/{d}.png" download="随墨录_市场温度计_{d}.png">下载今日高清竖卡 (PNG)</a><a class="btn sec" href="latest_wide.png" target="_blank">查看横版宽屏图</a><a class="btn sec" href="data.json" target="_blank">JSON 数据接口</a></div><img src="cards/{d}.png" alt="随墨录 A股市场温度计 {d}"/></div></div>
  <div class="panel"><div class="phd"><span>D // 历史日更档案（每个工作日 18:35 云端自动归档）</span><span class="mono">ARCHIVE</span></div><div class="pbd"><div class="arch-wrap">{arch_links}</div></div></div>
  <div class="footer"><div>数据源：全市场复权日线库（{b['total_stocks']:,}只A股）· 上交所官方每日ETF份额 · 日收盘价。<br/>免责声明：本页面仅作客观市场状态监测与白盒指标展示，不构成任何具体投资建议。</div><div class="mono" style="font-weight:900;color:#111215;">SUIMOLU // INKELSE CLOUD</div></div>
</div></body></html>"""


def render_pngs(v_html: str, h_html: str, v_out: Path, h_out: Path):
    with sync_playwright() as p:
        kw = {"headless": True, "args": ["--disable-gpu", "--no-sandbox"]}
        mac_chrome = Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
        if mac_chrome.exists():
            kw["executable_path"] = str(mac_chrome)
        browser = p.chromium.launch(**kw)
        for html, w, h, out in [(v_html, 1242, 1660, v_out), (h_html, 1600, 960, h_out)]:
            page = browser.new_page(viewport={"width": w, "height": h}, device_scale_factor=1)
            page.set_content(html, wait_until="load")
            page.evaluate("() => document.fonts.ready")
            page.wait_for_timeout(150)
            _ = page.screenshot()
            page.wait_for_timeout(120)
            page.screenshot(path=str(out), full_page=False)
            page.close()
        browser.close()


def build_caption(latest: dict) -> dict:
    d, b, ef, v, reg = latest["as_of_date"], latest["breadth"], latest["etf_flow"], latest["verdict"], latest["breadth"]["regime"]
    by_idx = ef["by_index"]
    top_pos = max(by_idx, key=lambda x: x["z_score"] if x["z_score"] is not None else -99)
    top_neg = min(by_idx, key=lambda x: x["z_score"] if x["z_score"] is not None else 99)
    title = f"A股市场温度计（{d[5:]}）｜{reg['zone']} · MA60 {b['pct_ma60']:.1f}%"
    body = "\n".join([
        f"【随墨录 · 每日一页市场温度计｜{d}】",
        f"状态：{reg['zone']}（{v['headline']}）",
        "",
        f"① 情绪宽度：全市场 {b['total_stocks']:,} 只A股中，站上 MA60 占 {b['pct_ma60']:.2f}%（2年分位 {b['pct_ma60_rank_2y']:.1f}%），站上 MA20 占 {b['pct_ma20']:.2f}%，当日上涨 {b['pct_up']:.1f}%。",
        f"② 宽基资金：7大宽基旗舰ETF合计净申赎 {fmt_signed(ef['total_flow_1d_yi'],'亿',1)}（稳健Z值 {ef['total_z_score']:+.2f}σ，近3日 {fmt_signed(ef['total_flow_3d_yi'],'亿',1)}）。"
        f"最突出流入：{top_pos['index_name']} {fmt_signed(top_pos['flow_1d_yi'],'亿',1)}（{top_pos['z_score']:+.2f}σ，连续{top_pos['streak_days']:+d}日）；"
        f"最弱/流出：{top_neg['index_name']} {fmt_signed(top_neg['flow_1d_yi'],'亿',1)}（{top_neg['z_score']:+.2f}σ）。",
        f"③ 白盒提示：{v['action']}",
        "",
        f"在线实时看板：{PUBLIC_BASE_URL}/",
        "#随墨录 #A股市场温度计 #ETF资金流 #市场宽度 #宏观研究",
    ])
    return {"as_of_date": d, "title": title, "body": body, "card_url": f"{PUBLIC_BASE_URL}/cards/{d}.png", "site_url": f"{PUBLIC_BASE_URL}/"}


# ─────────────────────────── 4. 推送（微信 PushPlus + Gmail 附件） ───────────────────────────
def wait_for_public_image(url: str, max_wait: int = 45) -> bool:
    deadline = time.time() + max_wait
    while time.time() < deadline:
        try:
            r = requests.head(url, timeout=8)
            if r.status_code == 200:
                return True
        except Exception:
            pass
        time.sleep(5)
    return False


def push_notifications(force_push: bool = False):
    latest = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    cap = json.loads(CAPTION_JSON.read_text(encoding="utf-8"))
    as_of = latest["as_of_date"]
    last_pub = STATE_FILE.read_text(encoding="utf-8").strip() if STATE_FILE.exists() else ""

    if last_pub == as_of and not force_push:
        print(f"[PUSH][SKIP] {as_of} 已发布过（非交易日/无新数据），跳过推送。")
        return

    live_ok = wait_for_public_image(cap["card_url"], max_wait=45)
    print(f"[PUSH] 公网卡片就绪检查 ({cap['card_url']}): {live_ok}")

    # 1. PushPlus 微信
    token = os.environ.get("PUSHPLUS_TOKEN", "").strip()
    if token:
        body_html = cap["body"].replace("\n", "<br/>")
        html = f"""<div style="font-family:-apple-system,PingFang SC,sans-serif;color:#111215;line-height:1.6;">
          <p style="font-size:13px;color:#525866;margin:0 0 10px 0;">
            ☁️ 云端自动更新完成：<a href="{cap['site_url']}">{cap['site_url']}</a><br/>
            👇 长按下方高清图保存，复制文案 15 秒发一页小绿书：
          </p>
          <div style="border:2px solid #111215;padding:6px;background:#F4F5F7;margin-bottom:14px;">
            <img src="{cap['card_url']}" style="width:100%;display:block;"/>
          </div>
          <div style="background:#F4F5F7;border-left:4px solid #FF4D00;padding:10px 12px;font-size:13.5px;">
            <strong>【小绿书标题】</strong><br/>{cap['title']}<br/><br/>
            <strong>【一键复制配文】</strong><br/>{body_html}
          </div></div>"""
        r = requests.post(
            "https://www.pushplus.plus/send",
            json={"token": token, "title": cap["title"], "content": html, "template": "html"},
            timeout=20,
        )
        print("[WECHAT]", r.status_code, r.text[:200])
    else:
        print("[WECHAT][SKIP] PUSHPLUS_TOKEN 未配置")

    # 2. Gmail 原图附件
    host = os.environ.get("SMTP_HOST", "").strip()
    port = int(os.environ.get("SMTP_PORT", "465") or "465")
    user = os.environ.get("SMTP_USER", "").strip()
    pwd = os.environ.get("SMTP_PASS", "").strip()
    to_addr = os.environ.get("EMAIL_TO", "").strip() or user
    if host and user and pwd and to_addr:
        msg = MIMEMultipart()
        msg["Subject"] = f"[随墨录云端日更] {cap['title']}"
        msg["From"] = user
        msg["To"] = to_addr
        msg.attach(MIMEText(f"云端在线温度计：{cap['site_url']}\n\n=== 标题 ===\n{cap['title']}\n\n=== 配文 ===\n{cap['body']}\n", "plain", "utf-8"))
        img = MIMEImage((REPO_ROOT / "latest_card.png").read_bytes(), name=f"suimolu_thermometer_{as_of}.png")
        img.add_header("Content-Disposition", "attachment", filename=f"suimolu_thermometer_{as_of}.png")
        msg.attach(img)
        try:
            if port == 465:
                with smtplib.SMTP_SSL(host, port, timeout=25) as srv:
                    srv.login(user, pwd)
                    srv.sendmail(user, [to_addr], msg.as_string())
            else:
                with smtplib.SMTP(host, port, timeout=25) as srv:
                    srv.starttls()
                    srv.login(user, pwd)
                    srv.sendmail(user, [to_addr], msg.as_string())
            print(f"[GMAIL] SENT -> {to_addr}")
        except Exception as e:
            print(f"[GMAIL][ERR] {type(e).__name__}: {e}")
    else:
        print("[GMAIL][SKIP] SMTP Secrets 未完整配置")

    STATE_FILE.write_text(as_of, encoding="utf-8")


def build_all():
    print(f"=== 随墨录云端温度计启动 ({datetime.now(BJ_TZ).strftime('%Y-%m-%d %H:%M:%S')} CST) ===")
    bdf, all_dates = update_a_share_breadth()
    latest_date = all_dates[-1]
    sh_df, px_df, sz_summary = sync_etf_data(all_dates[-95:], latest_date)
    flow_df, splits = compute_etf_flows(sh_df, px_df)

    as_of = min(latest_date, str(flow_df["date"].max()))
    b_cur = bdf[bdf["date"] == as_of].iloc[-1]
    b_prev = bdf[bdf["date"] < as_of].iloc[-1]
    f_cur = flow_df[flow_df["date"] == as_of]

    reg = classify_regime(float(b_cur["pct_ma60"]))
    cards = []
    for idx in INDEX_ORDER:
        sub = f_cur[f_cur["index_name"] == idx]
        if sub.empty:
            continue
        r = sub.iloc[0]
        zv = None if pd.isna(r["z_score"]) else round(float(r["z_score"]), 2)
        cards.append({
            "index_name": idx,
            "flow_1d_yi": round(float(r["flow_yi"]), 2),
            "flow_3d_yi": round(float(r["flow_3d"]), 2),
            "flow_5d_yi": round(float(r["flow_5d"]), 2),
            "aum_yi": round(float(r["aum_yi"]), 1),
            "z_score": zv,
            "std_z_score": None if pd.isna(r["std_z_score"]) else round(float(r["std_z_score"]), 2),
            "pct_rank_60d": None if pd.isna(r["pct_rank_60d"]) else round(float(r["pct_rank_60d"]), 1),
            "streak_days": int(r["streak_days"]),
            "n_etf": int(r["n_etf"]),
        })
    tot = f_cur[f_cur["index_name"] == "宽基合计"].iloc[0]
    verdict = build_verdict(float(b_cur["pct_ma60"]), tot, cards)
    as_of_iso = f"{as_of[:4]}-{as_of[4:6]}-{as_of[6:]}"

    latest_payload = {
        "schema_version": "1.1-cloud",
        "generated_at": datetime.now(BJ_TZ).strftime("%Y-%m-%d %H:%M:%S CST"),
        "as_of_date": as_of_iso,
        "as_of_raw": as_of,
        "breadth": {
            "total_stocks": int(b_cur["total_n"]),
            "pct_up": float(b_cur["pct_up"]),
            "pct_ma20": float(b_cur["pct_ma20"]),
            "pct_ma20_chg": round(float(b_cur["pct_ma20"] - b_prev["pct_ma20"]), 2),
            "pct_ma20_rank_2y": float(b_cur["pct_ma20_rank"]),
            "pct_ma60": float(b_cur["pct_ma60"]),
            "pct_ma60_chg": round(float(b_cur["pct_ma60"] - b_prev["pct_ma60"]), 2),
            "pct_ma60_rank_2y": float(b_cur["pct_ma60_rank"]),
            "pct_ma250": float(b_cur["pct_ma250"]),
            "pct_ma250_chg": round(float(b_cur["pct_ma250"] - b_prev["pct_ma250"]), 2),
            "pct_ma250_rank_2y": float(b_cur["pct_ma250_rank"]),
            "regime": reg,
        },
        "etf_flow": {
            "scope": "上交所 7 大宽基 13 只旗舰 ETF（60日样本外稳健 Z-score [Median+MAD]）",
            "total_aum_yi": round(float(tot["aum_yi"]), 1),
            "total_flow_1d_yi": round(float(tot["flow_yi"]), 2),
            "total_flow_3d_yi": round(float(tot["flow_3d"]), 2),
            "total_flow_5d_yi": round(float(tot["flow_5d"]), 2),
            "total_z_score": None if pd.isna(tot["z_score"]) else round(float(tot["z_score"]), 2),
            "total_streak_days": int(tot["streak_days"]),
            "by_index": cards,
            "szse_snapshot": sz_summary,
            "split_events_guarded": splits,
        },
        "verdict": verdict,
    }

    hist_60 = bdf[bdf["date"] <= as_of].tail(60)[["date", "pct_ma20", "pct_ma60", "pct_ma250", "pct_up"]].to_dict("records")
    history_payload = {"as_of": as_of_iso, "breadth_60d": hist_60}

    DATA_JSON.write_text(json.dumps(latest_payload, ensure_ascii=False, indent=2), encoding="utf-8")
    HISTORY_JSON.write_text(json.dumps(history_payload, ensure_ascii=False, indent=2), encoding="utf-8")

    # 渲染一页高清竖卡 + 横图
    v_html = build_vertical_html(latest_payload, history_payload)
    h_html = build_horizontal_html(latest_payload, history_payload)
    card_path = CARDS_DIR / f"{as_of_iso}.png"
    wide_path = REPO_ROOT / "latest_wide.png"
    render_pngs(v_html, h_html, card_path, wide_path)
    shutil.copy2(card_path, REPO_ROOT / "latest_card.png")

    # 更新公网响应式首页 & 配文
    arch_dates = sorted([p.stem for p in CARDS_DIR.glob("*.png")], reverse=True)
    (REPO_ROOT / "index.html").write_text(build_responsive_index_html(latest_payload, history_payload, arch_dates), encoding="utf-8")
    (REPO_ROOT / ".nojekyll").write_text("", encoding="utf-8")
    cap = build_caption(latest_payload)
    CAPTION_JSON.write_text(json.dumps(cap, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"[BUILD] 完成 {as_of_iso}: {reg['zone']} | MA60={b_cur['pct_ma60']}% | 宽基={tot['flow_yi']:+.1f}亿 (Z={latest_payload['etf_flow']['total_z_score']})")


def main():
    args = set(sys.argv[1:])
    force_push = ("--force-push" in args) or (os.environ.get("FORCE_PUSH", "").lower() == "true")
    if "--push-only" in args:
        push_notifications(force_push=force_push)
    elif "--build-only" in args:
        build_all()
    else:
        build_all()
        push_notifications(force_push=force_push)


if __name__ == "__main__":
    main()
