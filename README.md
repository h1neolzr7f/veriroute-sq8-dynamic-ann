# VeriRoute-SQ8: Machine-Checked Lock-Free 4×-Compressed Outlier-Resistant Dynamic Graph Vector Search

[![CI](https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml/badge.svg)](https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml)
[![HF Space](https://img.shields.io/badge/HuggingFace-Interactive%20Lab-yellow.svg)](https://huggingface.co/spaces/master-is-six/verified-ai-systems-lab)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24994614.svg)](https://doi.org/10.5281/zenodo.24994614)

Companion formally verified preprint & reproducibility artifact for **VeriRoute-SQ8** (implemented as `vs_crouting.h` over `vs_merit_graph.h` in `veric-systems` v1.5).

## Key Verified Results

1. **25 Machine-Checked Pure Lean 4.36.0 Theorems (`lean/VeriRouteSQ8Invariant.lean`)**:
   - Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `684` lines, `32,506` bytes.
   - Covers MERIT 64-bit versioned-edge ABA-safe deletion & 16-bit wrap counterexample (`65536`), sorted RobustPrune & repaired `RP-Tuning` reachability (plus witness of printed reciprocal typo in `arXiv:2602.08097v1` Thm. 3.1), zero-`sqrt` CRouting pruning & lossless prefix early-exit, exact zero-padding Block-128 FWHT $L_2^2$ isometry, and AVX2 `int32` overflow freedom up to `D = 32,768` (`2,130,739,200 < 2^31`).
2. **Official Million-Scale `SIFT-1M` (`1,000,000 × 128-D`, `512 MB → 128 MB`)**:
   - Equal-L0-edge `M = 32` Pareto frontier (`ef = 48..192`): consistent `1.70×–1.96×` 1T speedup over FP32 with **zero Recall@10 loss** (`9,616 QPS 1T / 28,757 8T` at `ef=48`; `R@10 = 0.8625` vs FP32 `0.8619` at `ef=192`).
   - **500,000-vector (50%) in-place deletion churn**: `4,501–15,264 del/s`, **`0` stale deleted IDs**, `0` rebuilds, `0` slot growth after 50k re-inserts (`allocated_slots == 1,000,000`).
   - **1M × `15×` outlier torture**: beats `USearch I8` by **`+10.0 pp` Recall@10** (`0.6311` vs `0.5309`) and **`2.03×` 1T QPS** (`9,451` vs `4,654`).
3. **Non-Power-of-Two `100,000 × 768-D` LLM Embeddings (`12×` Outliers) & TSan 8-Thread Proof**:
   - `dim_rot == 768` (`0%` padding waste vs 1024D): **`8,818 QPS 1T`** and **`P50/P99/P99.9 = 106.1 / 201.6 / 256.2 µs`**, outperforming `FAISS HNSWFlat` and `USearch F32/I8` on both 1T throughput and tail latency while rescuing **`+42.1 pp`** over Raw SQ8 and **`+8.0 pp`** over `USearch I8`.
   - Lock-free `vs_sq8_router_search_ctx` verified **`0 data races, 0 mismatches`** under 8-thread GCC ThreadSanitizer (`-fsanitize=thread`).

## Reproducibility

```bash
# 1. Verify Lean 4.36.0 proof directly
make lean

# 2. Run independent stdlib-only rational verifier + Lean axiom & SHA-256 audit
make verify

# 3. Regenerate publication vector figures from data/*.json
make figures

# 4. Compile preprint PDF & run 100/100 review harness
make pdf && make review
```
