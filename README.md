# Unconditional Bourgain–Chang Few-Products–Many-Sums, Few-Sums–Many-Products, Four-Way Sum/Difference/Product/Ratio Conjectures, Three-Set Sum–Product, Generalized AP/GP Multi-Fold Expansion, Approximate Subring Obstruction, and Low-Multiplicity Representation Trade-offs over Arbitrary Number Fields (Lean 4)

An **unconditional** Lean 4 (`v4.36.0`) formalization combining [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean)'s `Theorems.erdos_szemeredi_explicit` and `Theorems.erdos_szemeredi_three_sets` with Mathlib's Plünnecke–Ruzsa inequalities (`Finset.pluennecke_ruzsa_inequality_*`) to establish seven complete additive–multiplicative combinatorics laws over **arbitrary number fields** $K$.

All seven theorem statements in [`M19/Statement.lean`](M19/Statement.lean) are written in **100% pure Mathlib** (zero upstream `abc-lean` imports).

## Main Theorems (All 7 Unconditional, Zero `sorry`, Standard Axioms Only)

For every number field $K : \mathrm{Type}$:

1. **`M19.unconditional_bourgain_chang_few_products_many_sums`** (`BourgainChangFewProductsManySumsStmt`):
   - **Sharp $h$-fold exponent**: for every $h \ge 2$, $\delta \ge 0$ with $h \delta < h - 1$, $M > 0$, and $\varepsilon > 0$, there exists $c > 0$ such that every nonempty $A \subset K \setminus \{0\}$ with $\#(A \cdot A) \le M (\#A)^{1+\delta}$ or $\#(A / A) \le M (\#A)^{1+\delta}$ satisfies $c (\#A)^{h - \varepsilon} \le \#(h \cdot A)$.
   - **Arbitrary polynomial growth**: for every sub-quadratic doubling exponent $0 \le \delta < 1$, $M > 0$, and arbitrary $E \in \mathbb{R}$, there exist $h \ge 2$ and $c > 0$ such that $c (\#A)^E \le \#(h \cdot A)$.
2. **`M19.unconditional_few_sums_many_products`** (`FewSumsManyProductsStmt`):
   Dual Chang / Elekes–Ruzsa polynomial-doubling few-sums–many-products theorem (both sharp $h - \varepsilon$ exponent under $h \delta < h - 1$ and arbitrary target power $E \in \mathbb{R}$ for any $0 \le \delta < 1$), holding under either small sumset $\#(A + A) \le M (\#A)^{1+\delta}$ or small difference set $\#(A - A) \le M (\#A)^{1+\delta}$.
3. **`M19.unconditional_four_way_sum_diff_prod_ratio`** (`FourWaySumDiffProdRatioStmt`):
   For every $\varepsilon > 0$, simultaneous sharp $(2 - \varepsilon)$ lower bounds over $K$:
   - Difference–Ratio: $c (\#A)^{2 - \varepsilon} \le \max(\#(A - A), \#(A / A))$
   - Sum–Ratio: $c (\#A)^{2 - \varepsilon} \le \max(\#(A + A), \#(A / A))$
   - Difference–Product: $c (\#A)^{2 - \varepsilon} \le \max(\#(A - A), \#(A \cdot A))$
   - Arbitrary real $\varepsilon > 0$ number-field $h$-fold sum–product ($h \ge 1$): $c_h (\#A)^{h - \varepsilon} \le \max(\#(h \cdot A), \#(A^h))$.
4. **`M19.unconditional_three_set_asymptotic_sum_product`** (`ThreeSetAsymptoticSumProductStmt`):
   Threshold-free three-set & asymmetric two-set sum–product theorem over $K$: for all nonempty $A, B, C \subset K$ ($0 \notin A, 0 \notin C$),
   $$c \cdot \min(\#A \cdot \#B, \#A \cdot \#C) \cdot (\max(\#A, \#B, \#C))^{-\varepsilon} \le \max(\#(A + B), \#(A \cdot C)).$$
5. **`M19.unconditional_gap_multiplicative_expansion`** (`GAPMultiplicativeExpansionStmt`):
   For every dimension $d \ge 1$, $h \ge 2$, and $\varepsilon > 0$, every proper $d$-dimensional generalized arithmetic progression $P \subset K$ (and in particular every 1D arithmetic progression $\{a_0 + i s : 0 \le i < N\}$, $s \neq 0$) satisfies $c (\#P)^{h - \varepsilon} \le \#(P^h)$.
6. **`M19.unconditional_ggp_additive_expansion`** (`GGPAdditiveExpansionStmt`):
   Dual $h$-fold sum expansion for every proper $d$-dimensional generalized geometric progression $G \subset K \setminus \{0\}$ (and every non-degenerate 1D geometric progression $\{a_0 r^i : 0 \le i < N\}$): $c (\#G)^{h - \varepsilon} \le \#(h \cdot G)$.
7. **`M19.unconditional_subring_obstruction_and_low_rep_count`** (`SubringObstructionAndLowRepCountStmt`):
   - **Characteristic-zero approximate subring dichotomy**: for every $\varepsilon > 0$ and $C > 0$, no sufficiently large finite set $A \subset K$ satisfies both $\#(A + A) \le C (\#A)^{2 - \varepsilon}$ and $\#(A \cdot A) \le C (\#A)^{2 - \varepsilon}$ (nor, when $0 \notin A$, both $\#(A - A) \le C (\#A)^{2 - \varepsilon}$ and $\#(A / A) \le C (\#A)^{2 - \varepsilon}$).
   - **Many low-multiplicity $h$-fold representations**: for every $h \ge 2$ and $\varepsilon > 0$, there exists $c > 0$ such that every nonempty $A \subset K$ has either $\ge c (\#A)^{h - \varepsilon}$ distinct $h$-fold sums with $\le c^{-1} (\#A)^\varepsilon$ ordered representations, or $\ge c (\#A)^{h - \varepsilon}$ distinct $h$-fold products with $\le c^{-1} (\#A)^\varepsilon$ ordered representations.

## Architecture

| File | Lines | Purpose |
|---|---:|---|
| `M19/Statement.lean` | 188 | Pure-Mathlib definitions (`gapFinset`, `ggpFinset`, `sumRepCount`, `prodRepCount`) and all 7 theorem statements |
| `M19/NumberFieldSumProduct.lean` | 801 | Units-lifted multiplicative & additive Plünnecke–Ruzsa wrappers, threshold-free 3-set and $h$-fold sum–product proofs, GAP/GGP doubling bounds, and Markov low-multiplicity counting |
| `M19/Audit.lean` | 66 | Signature verification against `M19.Statement` and `#guard_msgs in #print axioms` for all 7 theorems |
| `M19.lean` | 3 | Root barrel import |
| **Total** | **1,058** | **0 errors, 0 warnings, default 200k heartbeats** |

## Verification & Status

- **Author-verified** on Lean `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, upstream `lsernau/abc-lean @ 6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, independently verified at <https://math.mit.edu/~drew/abc-lean/>).
- All 7 `#guard_msgs in #print axioms` checks pass strictly with `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `axiom`, or `native_decide`.
- Palomar manifests (`formalization.yaml`, `palomar-metadata.json`, `comparator.json`, `replay.sh`) are prepared in this repository and have **not yet** been submitted to or accepted by Palomar. See [`VERIFICATION.md`](VERIFICATION.md) for exact build metrics and SHA-256 checksums.

## License

Apache-2.0.
