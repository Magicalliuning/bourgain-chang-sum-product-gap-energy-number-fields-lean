# Verification Log (`M19`)

- **Date**: 2026-12-31 (CST)
- **Scope**: Author-side Lean 4 compilation, `#guard_msgs in #print axioms` audit, forbidden-token scan, and local/remote SHA-256 parity check. Not yet submitted to or independently reviewed by Palomar or external maintainers.
- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib Revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Upstream Dependency**: `lsernau/abc-lean` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (`Theorems.erdos_szemeredi_explicit`, `Theorems.erdos_szemeredi_three_sets`, independently verified at <https://math.mit.edu/~drew/abc-lean/>)
- **Build Command**: `lean -j2 -M8704 --root=.` (default `maxHeartbeats = 200000`)

## Module Build Metrics

| Module | Lines | Elapsed (s) | Peak RSS (GiB) | Warnings / Errors |
|---|---:|---:|---:|---|
| `M19.Statement` | 188 | 42.19 | 6.58 | 0 / 0 |
| `M19.NumberFieldSumProduct` | 801 | 73.88 | 7.07 | 0 / 0 |
| `M19.Audit` | 66 | 32.15 | 6.96 | 0 / 0 |
| `M19` | 3 | 36.57 | 6.95 | 0 / 0 |
| **Total** | **1,058** | **184.79** | **7.07 max** | **0 / 0** |

## Axiom & Forbidden-Token Audit

- Forbidden regex scan (`\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b` across `M19.lean` and `M19/`): **`CLEAN_ZERO_FORBIDDEN`**.
- All seven `#guard_msgs in #print axioms` declarations in `M19/Audit.lean` verified identically as `[propext, Classical.choice, Quot.sound]`:
  1. `M19.unconditional_bourgain_chang_few_products_many_sums`
  2. `M19.unconditional_few_sums_many_products`
  3. `M19.unconditional_four_way_sum_diff_prod_ratio`
  4. `M19.unconditional_three_set_asymptotic_sum_product`
  5. `M19.unconditional_gap_multiplicative_expansion`
  6. `M19.unconditional_ggp_additive_expansion`
  7. `M19.unconditional_subring_obstruction_and_low_rep_count`

## Verified SHA-256 Checksums (100% Local/Remote Parity)

```text
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
ee6444e660d44dcf5257943147cccb218a49d394abbf03e295b5ff9212f04c03  lakefile.toml
649912fed81c8f1498cb7555b27ba9e955cd9817088c0994e1cbf8500af6fbb8  M19.lean
163e3b326a67617234a45a32a034b4fe3cf856a818783253f8998b11ba5e3671  M19/Audit.lean
ddafab80f8607506ee6e10438fd579712b5c36e328f75216ae55d009f604ca84  M19/NumberFieldSumProduct.lean
b8dcf60daf1fe47c7b6d2decec41bad0aec9f0be1575745be68a339046634eee  M19/Statement.lean
```
