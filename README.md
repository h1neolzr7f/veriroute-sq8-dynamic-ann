# VeriRoute-SQ8: Machine-Checked Outlier-Resistant Dynamic Graph Vector Search with 4× Traversal Code Compression and Quiescent-Read Concurrency

[![CI](https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml/badge.svg)](https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml)
[![HF Space](https://img.shields.io/badge/HuggingFace-Interactive%20Lab-yellow.svg)](https://huggingface.co/spaces/master-is-six/verified-ai-systems-lab)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24994614.svg)](https://doi.org/10.5281/zenodo.24994614)

Companion formally verified preprint & reproducibility artifact (`v1.0.2`) for **VeriRoute-SQ8** (implemented as `vs_crouting.h` over `vs_merit_graph.h` in `veric-systems` `v1.5.2`, pinned commit `31ee96b936bf1d11139ad161b4e8431f268243d0`).

> **Review Status & Scope**: Neither a Zenodo DOI, green CI, nor machine-checked rational lemmas constitute independent peer review. Typed claim-to-evidence anchors live in `reports/claims_manifest.json`. Lock-free concurrency holds strictly for **quiescent read-only queries**; `4×` refers to **traversal working-set SQ8 code compression** while FP32 vectors remain resident for exact reranking (`4,117 B/vec` total on 768D) unless pure SQ8-only mode (`rerank_k=-1`) is selected.

## Key Verified Results (`v1.0.2`)

1. **28 Machine-Checked Pure Lean 4.36.0 Theorems (`lean/VeriRouteSQ8Invariant.lean`, 817 Lines, 38,987 Bytes)**:
   - Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
   - Covers MERIT 64-bit versioned-edge ABA-safe deletion & 16-bit wrap counterexample (`65536`), sorted RobustPrune & repaired `RP-Tuning` reachability, zero-`sqrt` CRouting pruning & lossless prefix early-exit, inductive FWHT butterfly-stage & cyclic-shift rational $L_2^2$ isometry, unclipped rational quantization $L_2^2$ error bound (`sq8_coord_sq_error_bound`), and all-stage AVX2 `int32` overflow freedom up to `D = 32,768` (enforced in C via `VS_SQ8_MAX_DIM_PAD`).
2. **Equal-Recall `768-D` Pareto Sweeps (`M=32`, Equal 1-Query API Loops, Exact `float64` GT)**:
   - **Real Transformer Embeddings (`20,000 × 768-D` `BAAI/bge-base-en-v1.5` on `fancyzhx/ag_news`, natural `1.23×` ratio; `data/bench_real_bge768d_pareto_v2.json`)**: `1.82×` faster than paired FP32 MERIT at equal `R@10 = 0.958` (`3,350` vs `1,841 QPS`), pure SQ8-only hits `3,869 QPS` at `R@10 = 0.955` (`18,011 QPS` at `0.903`), surpasses `USearch I8`'s `0.9136` ceiling (`0.9680`), survives 50% in-place deletion at `R@10 = 0.9642` (`0` rebuilds, `0` stale IDs, `0` slot growth, `4,117 B/vec` total RAM). Static read-only `FAISS HNSW` remains faster when vectors are low-outlier and zero deletions are needed.
   - **Synthetic `12×`-Outlier Stress Test (`20,000 × 768-D`, `12.08×` ratio; `data/bench_synth768d_pareto_v2.json`)**: achieves genuine **equal-recall Pareto dominance** at **`R@10 = 0.9925` (`3,655 QPS`, `P99 = 387 µs`)** over `FAISS HNSWFlat` (`R@10 = 0.9912`, `2,050 QPS`, `P99 = 1,406 µs` — **`1.78×` QPS & `3.64×` lower P99**), surpasses `FAISS HNSWSQ` (`0.9712` cap), accelerates paired FP32 MERIT by `2.79×` at `R@10 = 0.9960`, and survives 50% deletion at `R@10 = 0.9953` while `Raw SQ8` (`0.493`) and `USearch I8` (`0.071`) collapse.
3. **Official Million-Scale `SIFT-1M` (`1,000,000 × 128-D`) & Hardened C99/Python Safety**:
   - `1.70×–1.96×` 1T speedup over paired FP32 across `M=32` (`ef=48..192`) with zero Recall@10 loss (`0.8625` vs `0.8619`), 500,000 in-place deletions (`0` stale IDs, `0` full rebuilds, `0` slot growth on 50k re-inserts), and `veric-systems v1.5.2` hardened with NaN/Inf calibration guards, `saturation_ratio` telemetry, forced `max_version=3` wrap tests, `dim<=32768` enforcement, TSan 8T quiescent-read verification, and `python3 -O`-safe `ValueError` FFI checks.

## Reproducibility

```bash
make lean    # Verify Lean 4.36.0 proof directly (28 theorems, 817 lines)
make verify  # Independent stdlib-only exact rational verifier + SHA-256 audit
make figures # Regenerate vector figures directly from data/*.json
make pdf && make review
```
