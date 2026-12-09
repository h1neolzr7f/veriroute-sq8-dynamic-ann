#!/usr/bin/env python3
"""Standalone Reproducibility Harness for VeriRoute-SQ8 Benchmarks (SIFT-1M & 100k x 768D).

Zero private dependencies! Clones/uses public `veric-systems` (`include/vs_crouting.h` +
`python/veric_ann.py`) and optionally compares against installed `faiss` and `usearch`.

Usage:
  # Fast 10k x 768D smoke reproduction (~10s on any laptop):
  python3 scripts/repro_sift1m_and_768d.py --mode 768d --n 10000 --nq 200 --veric-dir /path/to/veric-systems

  # Full paper 100k x 768D (12x outliers) + P50/P95/P99/P99.9 tail latency:
  python3 scripts/repro_sift1m_and_768d.py --mode 768d --n 100000 --nq 1000 --veric-dir /path/to/veric-systems

  # Official SIFT-1M (downloads public ann-benchmarks HDF5 if absent):
  python3 scripts/repro_sift1m_and_768d.py --mode sift1m --veric-dir /path/to/veric-systems
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
import urllib.request
import numpy as np


def compute_exact_gt(base: np.ndarray, queries: np.ndarray, k: int = 10) -> np.ndarray:
    """Exact FP32 L2 brute-force ground truth (chunked to stay RAM-safe)."""
    nq = queries.shape[0]
    gt = np.empty((nq, k), dtype=np.int64)
    b_norm = (base ** 2).sum(axis=1)
    chunk = 200
    for s in range(0, nq, chunk):
        q = queries[s : s + chunk]
        d2 = (q ** 2).sum(axis=1, keepdims=True) + b_norm[None, :] - 2.0 * (q @ base.T)
        idx = np.argpartition(d2, k, axis=1)[:, :k]
        gt[s : s + chunk] = idx
    return gt


def recall_at_k(pred: list[list[int]], gt: np.ndarray, k: int = 10) -> float:
    hits = 0
    for row, g in zip(pred, gt):
        hits += len(set(row[:k]) & set(g[:k].tolist()))
    return hits / float(len(pred) * k)


def run_768d(veric_dir: str, n: int, nq: int, ef: int, max_deg: int, seed: int) -> dict:
    sys.path.insert(0, veric_dir)
    from python.veric_ann import VeriRouteIndex

    rng = np.random.default_rng(seed)
    d = 768
    base = rng.standard_normal((n, d)).astype(np.float32)
    queries = rng.standard_normal((nq, d)).astype(np.float32)
    # Inject 12x heavy-tailed LLM outlier channels
    base[:, :4] *= 12.0
    queries[:, :4] *= 12.0

    print(f"[768D] Computing exact FP32 ground truth for N={n}, NQ={nq}...")
    gt = compute_exact_gt(base, queries, k=10)

    out = {"N": n, "D": d, "NQ": nq, "ef": ef, "methods": {}}

    for label, use_fwht in (("veric_sq8_raw_1t", False), ("veric_sq8_fwht_1t", True)):
        idx = VeriRouteIndex(dim=d, initial_capacity=n, max_deg=max_deg, ef_construction=40, use_fwht=use_fwht)
        t0 = time.perf_counter()
        idx.add_batch(base, ids=range(n))
        idx.sync()
        build_s = time.perf_counter() - t0

        lat_us = []
        preds = []
        t1 = time.perf_counter()
        for qi in range(nq):
            ts = time.perf_counter()
            ids, _ = idx.search(queries[qi], k=10, ef=ef)
            lat_us.append((time.perf_counter() - ts) * 1e6)
            preds.append(ids)
        qps = nq / (time.perf_counter() - t1)
        r10 = recall_at_k(preds, gt, k=10)
        arr = np.array(lat_us)
        out["methods"][label] = {
            "dim_rot": idx.rot_dim,
            "build_s": round(build_s, 2),
            "qps": round(qps, 1),
            "r10": round(r10, 4),
            "p50_us": round(float(np.percentile(arr, 50)), 1),
            "p95_us": round(float(np.percentile(arr, 95)), 1),
            "p99_us": round(float(np.percentile(arr, 99)), 1),
            "p999_us": round(float(np.percentile(arr, 99.9)), 1),
        }
        if use_fwht:
            t2 = time.perf_counter()
            preds_mt, _ = idx.search_batch(queries, k=10, ef=ef)
            qps_mt = nq / (time.perf_counter() - t2)
            out["methods"]["veric_sq8_fwht_mt"] = {
                "qps": round(qps_mt, 1),
                "r10": round(recall_at_k(preds_mt, gt, k=10), 4),
            }

    # Optional industrial baselines if installed (FAISS & USearch)
    try:
        import faiss
        faiss.omp_set_num_threads(1)
        fidx = faiss.IndexHNSWFlat(d, 16)
        fidx.hnsw.efConstruction = 64
        fidx.hnsw.efSearch = ef
        fidx.add(base)
        t_f = time.perf_counter()
        _, f_ids = fidx.search(queries, 10)
        qps_f = nq / (time.perf_counter() - t_f)
        out["methods"]["faiss_hnsw_flat_1t"] = {
            "qps": round(qps_f, 1),
            "r10": round(recall_at_k(f_ids.tolist(), gt, k=10), 4),
        }
    except ImportError:
        pass

    try:
        from usearch.index import Index as UIndex
        uidx = UIndex(ndim=d, metric="l2sq", dtype="i8", connectivity=16, expansion_add=64, expansion_search=ef)
        uidx.add(np.arange(n, dtype=np.uint64), base, threads=1)
        t_u = time.perf_counter()
        u_preds = [uidx.search(queries[qi], 10, threads=1).keys.tolist() for qi in range(nq)]
        qps_u = nq / (time.perf_counter() - t_u)
        out["methods"]["usearch_i8_1t"] = {
            "qps": round(qps_u, 1),
            "r10": round(recall_at_k(u_preds, gt, k=10), 4),
        }
    except ImportError:
        pass
    return out


def run_sift1m(veric_dir: str, hdf5_path: str, max_deg: int, ef_c: int) -> dict:
    import h5py
    sys.path.insert(0, veric_dir)
    from python.veric_ann import VeriRouteIndex

    if not os.path.isfile(hdf5_path):
        url = "https://ann-benchmarks.com/sift-128-euclidean.hdf5"
        print(f"[SIFT-1M] Downloading {url} -> {hdf5_path}...")
        urllib.request.urlretrieve(url, hdf5_path)

    with h5py.File(hdf5_path, "r") as f:
        base = np.ascontiguousarray(f["train"][:], dtype=np.float32)
        queries = np.ascontiguousarray(f["test"][:2000], dtype=np.float32)
        gt = np.asarray(f["neighbors"][:2000, :10], dtype=np.int64)

    n, d = base.shape
    idx = VeriRouteIndex(dim=d, initial_capacity=n, max_deg=max_deg, ef_construction=ef_c, use_fwht=True)
    t0 = time.perf_counter()
    slots = idx.add_batch(base, ids=range(n))
    idx.sync()
    build_s = time.perf_counter() - t0

    pareto = {}
    for ef in (48, 64, 96, 128, 192):
        t1 = time.perf_counter()
        preds_1t = [idx.search(queries[q], k=10, ef=ef)[0] for q in range(len(queries))]
        qps_1t = len(queries) / (time.perf_counter() - t1)
        t2 = time.perf_counter()
        preds_mt, _ = idx.search_batch(queries, k=10, ef=ef)
        qps_mt = len(queries) / (time.perf_counter() - t2)
        pareto[f"ef{ef}"] = {
            "fwht_1t_qps": round(qps_1t, 1),
            "fwht_mt_qps": round(qps_mt, 1),
            "r10": round(recall_at_k(preds_1t, gt, k=10), 4),
        }

    # 500k (50%) in-place deletion churn test
    t_del = time.perf_counter()
    deleted_set = set()
    for i in range(0, n, 2):
        idx.delete(slots[i])
        deleted_set.add(i)
    del_s = time.perf_counter() - t_del
    post_preds, _ = idx.search_batch(queries, k=10, ef=96)
    stale = sum(1 for row in post_preds for x in row if x in deleted_set)
    return {
        "dataset": "SIFT-1M",
        "N": n,
        "D": d,
        "max_deg": max_deg,
        "build_s": round(build_s, 1),
        "pareto": pareto,
        "churn_500k": {
            "delete_s": round(del_s, 2),
            "del_per_s": round((n // 2) / del_s, 1),
            "stale_ids": stale,
            "live_after": idx.live_count,
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone VeriRoute-SQ8 reproducibility harness.")
    ap.add_argument("--mode", choices=("768d", "sift1m"), default="768d")
    ap.add_argument("--veric-dir", required=True, help="Path to public `veric-systems` checkout.")
    ap.add_argument("--n", type=int, default=10000)
    ap.add_argument("--nq", type=int, default=200)
    ap.add_argument("--ef", type=int, default=64)
    ap.add_argument("--max-deg", type=int, default=16)
    ap.add_argument("--seed", type=int, default=20261209)
    ap.add_argument("--sift-hdf5", default="sift-128-euclidean.hdf5")
    ap.add_argument("--out", default="")
    args = ap.parse_args()

    res = (
        run_768d(args.veric_dir, args.n, args.nq, args.ef, args.max_deg, args.seed)
        if args.mode == "768d"
        else run_sift1m(args.veric_dir, args.sift_hdf5, args.max_deg, 64)
    )
    print(json.dumps(res, indent=2))
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2)


if __name__ == "__main__":
    main()
