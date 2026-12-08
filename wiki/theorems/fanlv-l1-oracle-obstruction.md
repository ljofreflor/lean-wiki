# Theorem: Fan–Lv L₁ strong-oracle rate obstruction

**Stable ID:** `thm:fanlv-l1-oracle-obstruction`  
**Source:** Fan & Lv (2011), §4 / Theorem T4 discussion  
**Lean:** `LeanWikiLib.Statistics.FanLv2011.not_l1_oracle_rates_of_diverging_support`

## Statement

If a penalty schedule attempts both

* `0 ≤ λₙ ≤ C n^{-1/2}` eventually, and
* `λₙ ≫ √(sₙ/n)` (for every `K > 0`, eventually `K √(sₙ/n) < λₙ`),

then eventually `sₙ < 1/4`. Consequently, if `sₙ → ∞`, no such schedule exists.

## Status

**Proved in Lean** (deterministic rate algebra). This is the paper’s reason that L₁ PMLE generally lacks the strong oracle property under diverging dimensionality.

## Links

- [src:fanlv2011npdim](../sources/fanlv2011npdim.md)
- [frontier:diverging-p-2026-12](../frontiers/diverging-p-2026-12.md)
