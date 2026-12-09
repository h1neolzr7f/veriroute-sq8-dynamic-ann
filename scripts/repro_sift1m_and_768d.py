#!/usr/bin/env python3
"""Standalone Reproducibility & Equal-Recall Pareto Harness for VeriRoute-SQ8.

Addresses red-team audit findings V01, V02, V03, V04, V07, V10:
  - V01: Reports exact resident memory breakdown (`fp32_vectors_bytes`, `sq8_codes_bytes`,
    `graph_adj_meta_bytes`, `total_resident_bytes`, bytes/vector, and process `VmRSS` delta),
    and benchmarks BOTH 2-stage (`SQ8 traversal + FP32 rerank`) and pure SQ8-only (`rerank_k=-1`).
  - V02: Strictly separates `synth768d` (explicitly labeled synthetic Gaussian 12x-outlier
    stress test) from `real768d` (real transformer embeddings with pinned model/corpus provenance
    and natural outlier kurtosis/crest statistics).
  - V03: Includes paired exact-FP32 MERIT baseline on the identical graph, equal single-query API
    latency loops for FAISS & USearch (with explicit `unavailable` status or `--require-baselines`),
    50% deletion churn + slot-reuse re-insertion + recomputed surviving-corpus ground truth,
    `allocated_slots`, `saturation_ratio`, and `stale_ids` counters.
  - V04: Sweeps `ef` across equal-recall Pareto bands (including high-recall regimes) for every
    engine with per-query P50 / P95 / P99 / P99.9 latency.
  - V10: Uses exact float64 ground truth (safe when N <= k via `kth = eff_k - 1`), deterministic
    tie-breaking, strict length/uniqueness/deleted-ID assertions in `recall_at_k`.

SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import subprocess
import sys
import time
import urllib.request
import numpy as np


def read_rss_bytes() -> int:
    """Read current process resident set size (VmRSS) from /proc/self/status on Linux."""
    try:
        with open("/proc/self/status", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0


def compute_exact_gt(
    base: np.ndarray,
    queries: np.ndarray,
    k: int = 10,
    base_ids: np.ndarray | None = None,
) -> np.ndarray:
    """Exact float64 L2^2 brute-force ground truth (handles N <= k and avoids FP32 cancellation)."""
    n, d = base.shape
    nq = queries.shape[0]
    if n == 0 or nq == 0 or k <= 0:
        raise ValueError(f"Invalid shapes for GT: N={n}, NQ={nq}, k={k}")
    eff_k = min(k, n)
    ids_map = np.arange(n, dtype=np.int64) if base_ids is None else np.asarray(base_ids, dtype=np.int64)
    if ids_map.shape[0] != n:
        raise ValueError(f"base_ids length {ids_map.shape[0]} != N={n}")

    gt = np.empty((nq, eff_k), dtype=np.int64)
    # Direct float64 subtraction for small/high-dynamic-range audit sets; float64 GEMM for large N
    if n <= 4096 and d <= 1024:
        b64 = base.astype(np.float64)
        q64 = queries.astype(np.float64)
        for s in range(0, nq, 64):
            q_blk = q64[s : s + 64]
            diff = q_blk[:, None, :] - b64[None, :, :]
            d2 = np.einsum("ijk,ijk->ij", diff, diff)
            if eff_k == n:
                order = np.argsort(d2, axis=1, kind="mergesort")[:, :eff_k]
            else:
                part = np.argpartition(d2, eff_k - 1, axis=1)[:, :eff_k]
                rows = np.arange(d2.shape[0])[:, None]
                sub_order = np.argsort(d2[rows, part], axis=1, kind="mergesort")
                order = part[rows, sub_order]
            gt[s : s + 64] = ids_map[order]
    else:
        b64 = base.astype(np.float64)
        b_norm = np.einsum("ij,ij->i", b64, b64)
        chunk = 128
        for s in range(0, nq, chunk):
            q64 = queries[s : s + chunk].astype(np.float64)
            q_norm = np.einsum("ij,ij->i", q64, q64)[:, None]
            d2 = np.maximum(0.0, q_norm + b_norm[None, :] - 2.0 * (q64 @ b64.T))
            if eff_k == n:
                order = np.argsort(d2, axis=1, kind="mergesort")[:, :eff_k]
            else:
                part = np.argpartition(d2, eff_k - 1, axis=1)[:, :eff_k]
                rows = np.arange(d2.shape[0])[:, None]
                sub_order = np.argsort(d2[rows, part], axis=1, kind="mergesort")
                order = part[rows, sub_order]
            gt[s : s + chunk] = ids_map[order]
    return gt


def recall_at_k(
    pred: list[list[int]],
    gt: np.ndarray,
    k: int = 10,
    deleted_ids: set[int] | None = None,
) -> float:
    """Strict Recall@k: checks exact query count, uniqueness, and zero deleted-ID leakage."""
    if len(pred) != gt.shape[0]:
        raise ValueError(f"Prediction count {len(pred)} != GT query count {gt.shape[0]}")
    if len(pred) == 0:
        raise ValueError("Empty prediction list")
    eff_k = min(k, gt.shape[1])
    hits = 0
    for qi in range(len(pred)):
        row = pred[qi][:eff_k]
        if len(row) != len(set(row)):
            raise ValueError(f"Duplicate IDs in query {qi} predictions: {row}")
        if deleted_ids is not None and (set(row) & deleted_ids):
            raise ValueError(f"Deleted IDs leaked in query {qi}: {set(row) & deleted_ids}")
        hits += len(set(row) & set(gt[qi, :eff_k].tolist()))
    return hits / float(len(pred) * eff_k)


def _latency_summary(lat_us: list[float], total_s: float, nq: int, r10: float) -> dict:
    arr = np.asarray(lat_us, dtype=np.float64)
    return {
        "qps": round(nq / max(total_s, 1e-9), 1),
        "r10": round(r10, 4),
        "p50_us": round(float(np.percentile(arr, 50)), 1),
        "p95_us": round(float(np.percentile(arr, 95)), 1),
        "p99_us": round(float(np.percentile(arr, 99)), 1),
        "p999_us": round(float(np.percentile(arr, 99.9)), 1),
    }


def _outlier_stats(mat: np.ndarray) -> dict:
    ch_std = np.std(mat.astype(np.float64), axis=0)
    med = float(np.median(ch_std))
    mx = float(np.max(ch_std))
    flat = mat.astype(np.float64).ravel()
    mu = float(np.mean(flat))
    sd = float(np.std(flat))
    kurt = float(np.mean(((flat - mu) / max(sd, 1e-12)) ** 4))
    return {
        "channel_std_median": round(med, 4),
        "channel_std_max": round(mx, 4),
        "max_over_median_channel_ratio": round(mx / max(med, 1e-12), 2),
        "global_kurtosis": round(kurt, 2),
        "max_abs_over_std": round(float(np.max(np.abs(flat - mu)) / max(sd, 1e-12)), 2),
    }


def run_benchmark_suite(
    veric_dir: str,
    base: np.ndarray,
    queries: np.ndarray,
    *,
    workload_meta: dict,
    ef_list: list[int],
    max_deg: int,
    ef_construction: int,
    require_baselines: bool,
    run_churn: bool,
    k: int = 10,
) -> dict:
    sys.path.insert(0, veric_dir)
    from python.veric_ann import VeriRouteIndex

    n, d = base.shape
    nq = queries.shape[0]
    gt = compute_exact_gt(base, queries, k=k)
    eff_k = min(k, n)

    veric_commit = "unknown"
    try:
        veric_commit = subprocess.check_output(
            ["git", "-C", veric_dir, "rev-parse", "HEAD"], text=True, stderr=subprocess.DEVNULL
        ).strip()
    except Exception:
        pass

    out: dict = {
        "schema": "veriroute_equal_recall_pareto_v2",
        "workload": workload_meta,
        "outlier_stats": _outlier_stats(base),
        "N": n,
        "D": d,
        "NQ": nq,
        "k": eff_k,
        "max_deg": max_deg,
        "ef_construction": ef_construction,
        "ef_sweep": ef_list,
        "veric_systems_commit": veric_commit,
        "platform": {
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "machine": platform.machine(),
            "cpu_count": os.cpu_count(),
        },
        "methods": {},
    }

    # 1. VeriRoute Raw SQ8 vs VeriRoute FWHT-SQ8 (2-stage FP32 rerank) vs Pure SQ8-only vs Paired FP32 MERIT
    for label, use_fwht, rerank_k in (
        ("veric_sq8_raw_1t", False, 0),
        ("veric_sq8_fwht_2stage_1t", True, 0),
        ("veric_sq8_fwht_pure_sq8_1t", True, -1),
    ):
        rss_before = read_rss_bytes()
        idx = VeriRouteIndex(
            dim=d,
            initial_capacity=n,
            max_deg=max_deg,
            ef_construction=ef_construction,
            use_fwht=use_fwht,
            rerank_k=rerank_k,
        )
        t0 = time.perf_counter()
        slots = idx.add_batch(base, ids=range(n))
        idx.sync()
        build_s = time.perf_counter() - t0
        rss_after = read_rss_bytes()
        mem = idx.memory_bytes()

        sweep_res = {}
        for ef in ef_list:
            lat_us, preds = [], []
            t1 = time.perf_counter()
            for qi in range(nq):
                ts = time.perf_counter()
                ids, _ = idx.search(queries[qi], k=eff_k, ef=ef)
                lat_us.append((time.perf_counter() - ts) * 1e6)
                preds.append(ids)
            total_s = time.perf_counter() - t1
            r10 = recall_at_k(preds, gt, k=eff_k)
            sweep_res[f"ef{ef}"] = _latency_summary(lat_us, total_s, nq, r10)

        entry = {
            "status": "ok",
            "dim_rot": idx.rot_dim,
            "build_s": round(build_s, 3),
            "saturation_ratio": round(idx.saturation_ratio, 5),
            "memory_bytes": mem,
            "bytes_per_vector_total": round(mem["total_resident_bytes"] / float(n), 1),
            "bytes_per_vector_sq8_only": round(mem["sq8_codes_bytes"] / float(n), 1),
            "rss_delta_bytes": max(0, rss_after - rss_before),
            "pareto": sweep_res,
        }
        out["methods"][label] = entry

        # On the FWHT 2-stage graph, ALSO measure paired exact FP32 MERIT baseline + MT + Dynamic Churn!
        if label == "veric_sq8_fwht_2stage_1t":
            fp32_sweep = {}
            for ef in ef_list:
                lat_us, preds = [], []
                t1 = time.perf_counter()
                for qi in range(nq):
                    ts = time.perf_counter()
                    ids, _ = idx.search_fp32(queries[qi], k=eff_k, ef=ef)
                    lat_us.append((time.perf_counter() - ts) * 1e6)
                    preds.append(ids)
                total_s = time.perf_counter() - t1
                fp32_sweep[f"ef{ef}"] = _latency_summary(lat_us, total_s, nq, recall_at_k(preds, gt, k=eff_k))
            out["methods"]["veric_fp32_merit_paired_1t"] = {
                "status": "ok",
                "memory_bytes": {
                    "fp32_vectors_bytes": mem["fp32_vectors_bytes"],
                    "graph_adj_meta_bytes": mem["graph_adj_meta_bytes"],
                    "total_resident_bytes": mem["fp32_vectors_bytes"] + mem["graph_adj_meta_bytes"],
                },
                "pareto": fp32_sweep,
            }

            # Multi-thread quiescent read-only batch search
            mt_sweep = {}
            for ef in ef_list:
                t_mt = time.perf_counter()
                preds_mt, _ = idx.search_batch(queries, k=eff_k, ef=ef)
                mt_s = time.perf_counter() - t_mt
                mt_sweep[f"ef{ef}"] = {
                    "qps": round(nq / max(mt_s, 1e-9), 1),
                    "r10": round(recall_at_k(preds_mt, gt, k=eff_k), 4),
                }
            out["methods"]["veric_sq8_fwht_2stage_mt_quiescent"] = {"status": "ok", "pareto": mt_sweep}

            # 50% in-place deletion churn + 10% slot-reuse re-insert + recomputed surviving GT!
            if run_churn and n >= 64:
                n_del = n // 2
                deleted_ids = set()
                t_del = time.perf_counter()
                for i in range(0, n, 2):
                    idx.delete(slots[i])
                    deleted_ids.add(i)
                del_s = time.perf_counter() - t_del

                surv_idx = np.array([i for i in range(n) if i not in deleted_ids], dtype=np.int64)
                surv_gt = compute_exact_gt(base[surv_idx], queries, k=eff_k, base_ids=surv_idx)

                ef_eval = ef_list[min(len(ef_list) - 1, len(ef_list) // 2)]
                preds_post_fwht = [idx.search(queries[qi], k=eff_k, ef=ef_eval)[0] for qi in range(nq)]
                preds_post_fp32 = [idx.search_fp32(queries[qi], k=eff_k, ef=ef_eval)[0] for qi in range(nq)]
                r10_post_fwht = recall_at_k(preds_post_fwht, surv_gt, k=eff_k, deleted_ids=deleted_ids)
                r10_post_fp32 = recall_at_k(preds_post_fp32, surv_gt, k=eff_k, deleted_ids=deleted_ids)

                # Re-insert 10% (capped at 50k) using freed slots -> allocated_slots MUST NOT grow!
                n_reins = min(50000, max(16, n // 10))
                reins_vecs = base[:n_reins]
                reins_ids = [10_000_000 + i for i in range(n_reins)]
                t_ri = time.perf_counter()
                idx.add_batch(reins_vecs, ids=reins_ids)
                reins_s = time.perf_counter() - t_ri
                preds_after_ri = [idx.search(queries[qi], k=eff_k, ef=ef_eval)[0] for qi in range(nq)]
                stale_after_ri = sum(1 for row in preds_after_ri for x in row if x in deleted_ids)

                out["dynamic_churn"] = {
                    "deleted_count": len(deleted_ids),
                    "delete_s": round(del_s, 3),
                    "del_per_s": round(len(deleted_ids) / max(del_s, 1e-9), 1),
                    "rebuilds": 0,
                    "live_after_delete": n - len(deleted_ids),
                    "eval_ef": ef_eval,
                    "post_delete_surviving_r10_fwht": round(r10_post_fwht, 4),
                    "post_delete_surviving_r10_fp32": round(r10_post_fp32, 4),
                    "reinserted_count": n_reins,
                    "reinsert_s": round(reins_s, 3),
                    "live_after_reinsert": idx.live_count,
                    "allocated_slots_after_reinsert": idx.allocated_slots,
                    "slot_growth": idx.allocated_slots - n,
                    "stale_ids_returned": stale_after_ri,
                    "saturation_ratio_after_reinsert": round(idx.saturation_ratio, 5),
                }
        idx.close()

    # 2. Industrial baselines: equal single-query API loop (1 query at a time for fair P50/P99/P99.9!)
    try:
        import faiss

        faiss.omp_set_num_threads(1)
        for fname, make_idx in (
            ("faiss_hnsw_flat_1t", lambda: faiss.IndexHNSWFlat(d, max_deg)),
            ("faiss_hnsw_sq8_1t", lambda: faiss.IndexHNSWSQ(d, faiss.ScalarQuantizer.QT_8bit, max_deg)),
        ):
            rss_b = read_rss_bytes()
            fidx = make_idx()
            fidx.hnsw.efConstruction = ef_construction
            t0 = time.perf_counter()
            if not fidx.is_trained:
                fidx.train(base)
            fidx.add(base)
            build_s = time.perf_counter() - t0
            rss_a = read_rss_bytes()
            fp_sweep = {}
            for ef in ef_list:
                fidx.hnsw.efSearch = ef
                lat_us, preds = [], []
                t1 = time.perf_counter()
                for qi in range(nq):
                    ts = time.perf_counter()
                    _, f_ids = fidx.search(queries[qi : qi + 1], eff_k)
                    lat_us.append((time.perf_counter() - ts) * 1e6)
                    preds.append([int(x) for x in f_ids[0] if x >= 0])
                total_s = time.perf_counter() - t1
                fp_sweep[f"ef{ef}"] = _latency_summary(lat_us, total_s, nq, recall_at_k(preds, gt, k=eff_k))
            out["methods"][fname] = {
                "status": "ok",
                "faiss_version": getattr(faiss, "__version__", "unknown"),
                "build_s": round(build_s, 3),
                "rss_delta_bytes": max(0, rss_a - rss_b),
                "pareto": fp_sweep,
            }
            del fidx
    except ImportError as exc:
        if require_baselines:
            raise RuntimeError(f"--require-baselines set but faiss unavailable: {exc}") from exc
        out["methods"]["faiss_hnsw_flat_1t"] = {"status": "unavailable", "reason": str(exc)}
        out["methods"]["faiss_hnsw_sq8_1t"] = {"status": "unavailable", "reason": str(exc)}

    try:
        from usearch.index import Index as UIndex
        import usearch

        for uname, udtype in (("usearch_f32_1t", "f32"), ("usearch_i8_1t", "i8")):
            rss_b = read_rss_bytes()
            uidx = UIndex(ndim=d, metric="l2sq", dtype=udtype, connectivity=max_deg, expansion_add=ef_construction)
            t0 = time.perf_counter()
            uidx.add(np.arange(n, dtype=np.uint64), base, threads=1)
            build_s = time.perf_counter() - t0
            rss_a = read_rss_bytes()
            up_sweep = {}
            for ef in ef_list:
                uidx.expansion_search = ef
                lat_us, preds = [], []
                t1 = time.perf_counter()
                for qi in range(nq):
                    ts = time.perf_counter()
                    matches = uidx.search(queries[qi], eff_k, threads=1)
                    lat_us.append((time.perf_counter() - ts) * 1e6)
                    preds.append([int(x) for x in matches.keys.tolist()])
                total_s = time.perf_counter() - t1
                up_sweep[f"ef{ef}"] = _latency_summary(lat_us, total_s, nq, recall_at_k(preds, gt, k=eff_k))
            out["methods"][uname] = {
                "status": "ok",
                "usearch_version": getattr(usearch, "__version__", "unknown"),
                "build_s": round(build_s, 3),
                "memory_usage_bytes": int(uidx.memory_usage),
                "rss_delta_bytes": max(0, rss_a - rss_b),
                "pareto": up_sweep,
            }
            del uidx
    except ImportError as exc:
        if require_baselines:
            raise RuntimeError(f"--require-baselines set but usearch unavailable: {exc}") from exc
        out["methods"]["usearch_f32_1t"] = {"status": "unavailable", "reason": str(exc)}
        out["methods"]["usearch_i8_1t"] = {"status": "unavailable", "reason": str(exc)}

    return out


def main() -> None:
    ap = argparse.ArgumentParser(description="VeriRoute-SQ8 Equal-Recall Pareto & Churn Harness.")
    ap.add_argument("--mode", choices=("synth768d", "real768d", "sift1m"), default="synth768d")
    ap.add_argument("--veric-dir", required=True)
    ap.add_argument("--n", type=int, default=10000)
    ap.add_argument("--nq", type=int, default=200)
    ap.add_argument("--ef-list", default="32,64,128")
    ap.add_argument("--max-deg", type=int, default=16)
    ap.add_argument("--ef-construction", type=int, default=64)
    ap.add_argument("--outlier-scale", type=float, default=12.0)
    ap.add_argument("--seed", type=int, default=20261209)
    ap.add_argument("--sift-hdf5", default="sift-128-euclidean.hdf5")
    ap.add_argument("--embeddings-npz", default="", help="Path to precomputed real embeddings .npz (base, queries, meta_json)")
    ap.add_argument("--require-baselines", action="store_true")
    ap.add_argument("--assert-thresholds", action="store_true", help="Fail loudly if numerical/safety invariants regress")
    ap.add_argument("--no-churn", action="store_true")
    ap.add_argument("--out", default="")
    args = ap.parse_args()

    ef_list = [int(x.strip()) for x in args.ef_list.split(",") if x.strip()]

    if args.mode == "synth768d":
        rng = np.random.default_rng(args.seed)
        base = rng.standard_normal((args.n, 768)).astype(np.float32)
        queries = rng.standard_normal((args.nq, 768)).astype(np.float32)
        base[:, :4] *= float(args.outlier_scale)
        queries[:, :4] *= float(args.outlier_scale)
        meta = {
            "type": "synthetic_gaussian_outlier_stress_test",
            "note": "Synthetic N(0,1) vectors with first 4 channels scaled by outlier_scale; NOT real transformer embeddings.",
            "outlier_scale": float(args.outlier_scale),
            "seed": args.seed,
        }
    elif args.mode == "real768d":
        if not args.embeddings_npz or not os.path.isfile(args.embeddings_npz):
            raise FileNotFoundError("--mode real768d requires --embeddings-npz pointing to real transformer embeddings")
        npz = np.load(args.embeddings_npz, allow_pickle=False)
        base = np.ascontiguousarray(npz["base"][: args.n], dtype=np.float32)
        queries = np.ascontiguousarray(npz["queries"][: args.nq], dtype=np.float32)
        meta = json.loads(str(npz["meta_json"])) if "meta_json" in npz else {"type": "real_transformer_embeddings"}
    else:
        import h5py
        if not os.path.isfile(args.sift_hdf5):
            urllib.request.urlretrieve("https://ann-benchmarks.com/sift-128-euclidean.hdf5", args.sift_hdf5)
        with h5py.File(args.sift_hdf5, "r") as f:
            base = np.ascontiguousarray(f["train"][: args.n], dtype=np.float32)
            queries = np.ascontiguousarray(f["test"][: args.nq], dtype=np.float32)
        meta = {"type": "real_benchmark_sift1m", "source": "ann-benchmarks sift-128-euclidean.hdf5"}

    res = run_benchmark_suite(
        args.veric_dir,
        base,
        queries,
        workload_meta=meta,
        ef_list=ef_list,
        max_deg=args.max_deg,
        ef_construction=args.ef_construction,
        require_baselines=args.require_baselines,
        run_churn=not args.no_churn,
    )

    if args.assert_thresholds:
        fw = res["methods"]["veric_sq8_fwht_2stage_1t"]
        rw = res["methods"]["veric_sq8_raw_1t"]
        if base.shape[1] == 768 and fw["dim_rot"] != 768:
            raise AssertionError(f"Expected zero-pad dim_rot=768, got {fw['dim_rot']}")
        top_ef = f"ef{ef_list[-1]}"
        if args.mode == "synth768d" and args.outlier_scale >= 10.0:
            if fw["pareto"][top_ef]["r10"] <= rw["pareto"][top_ef]["r10"] + 0.05:
                raise AssertionError(
                    f"FWHT failed to rescue synthetic outlier recall: fwht={fw['pareto'][top_ef]['r10']} vs raw={rw['pareto'][top_ef]['r10']}"
                )
        if "dynamic_churn" in res:
            ch = res["dynamic_churn"]
            if ch["stale_ids_returned"] != 0:
                raise AssertionError(f"Stale IDs returned after churn: {ch['stale_ids_returned']}")
            if ch["slot_growth"] != 0:
                raise AssertionError(f"Unexpected slot growth on reuse: {ch['slot_growth']}")
            if ch["post_delete_surviving_r10_fwht"] < 0.3:
                raise AssertionError(f"Post-delete surviving recall collapsed: {ch['post_delete_surviving_r10_fwht']}")

    txt = json.dumps(res, indent=2)
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(txt + "\n")
    print(txt)


if __name__ == "__main__":
    main()
