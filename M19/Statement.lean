import Mathlib

/-!
# Statements: Bourgain–Chang Few-Products–Many-Sums, Few-Sums–Many-Products, Four-Way
# Sum/Difference/Product/Ratio Conjectures, Three-Set Sum–Product, Generalized AP/GP Multi-Fold
# Expansion, Approximate Subring Obstruction, and Low-Multiplicity Representation Trade-offs
# over Arbitrary Number Fields `K` (`M19`)

100% pure-Mathlib statement definitions (zero upstream `abc-lean` imports).
-/

open Finset
open scoped BigOperators Pointwise

namespace M19

/-- A `d`-dimensional generalized arithmetic progression (GAP) in `K`:
`{a₀ + ∑ i, n_i * step_i | 0 ≤ n_i < L_i}`. -/
def gapFinset {K : Type*} [Semiring K] [DecidableEq K] {d : ℕ}
    (a₀ : K) (step : Fin d → K) (L : Fin d → ℕ) : Finset K :=
  (Fintype.piFinset fun i : Fin d => Finset.range (L i)).image
    fun n => a₀ + ∑ i : Fin d, (n i : K) * step i

/-- A `d`-dimensional generalized geometric progression (GGP) in `K`:
`{a₀ * ∏ i, ratio_i ^ n_i | 0 ≤ n_i < L_i}`. -/
def ggpFinset {K : Type*} [CommMonoid K] [DecidableEq K] {d : ℕ}
    (a₀ : K) (ratio : Fin d → K) (L : Fin d → ℕ) : Finset K :=
  (Fintype.piFinset fun i : Fin d => Finset.range (L i)).image
    fun n => a₀ * ∏ i : Fin d, (ratio i) ^ (n i)

/-- Number of ordered `h`-tuples `(a_1, ..., a_h) ∈ A^h` whose sum equals `s`. -/
def sumRepCount {K : Type*} [AddCommMonoid K] [DecidableEq K]
    (A : Finset K) (h : ℕ) (s : K) : ℕ :=
  ((Fintype.piFinset fun _ : Fin h => A).filter fun t => ∑ i : Fin h, t i = s).card

/-- Number of ordered `h`-tuples `(a_1, ..., a_h) ∈ A^h` whose product equals `p`. -/
def prodRepCount {K : Type*} [CommMonoid K] [DecidableEq K]
    (A : Finset K) (h : ℕ) (p : K) : ℕ :=
  ((Fintype.piFinset fun _ : Fin h => A).filter fun t => ∏ i : Fin h, t i = p).card

/-- **Theorem 1 (Full Bourgain–Chang Polynomial-Doubling Few-Products–Many-Sums Conjecture over
ALL Number Fields `K`)**:
1. Sharp `h`-fold exponent: for every number field `K`, `h ≥ 2`, `δ ≥ 0` with `h * δ < h - 1`,
   `M > 0`, and `ε > 0`, there exists `c > 0` such that every nonempty `A ⊆ K` with `0 ∉ A`
   satisfying either `#(A * A) ≤ M * (#A)^(1 + δ)` or `#(A / A) ≤ M * (#A)^(1 + δ)` satisfies
   `c * (#A)^(h - ε) ≤ #(h • A)`.
2. Arbitrary power growth for any sub-quadratic doubling `0 ≤ δ < 1`: for every `E : ℝ`, there
   exist `h ≥ 2` and `c > 0` such that `c * (#A)^E ≤ #(h • A)`. -/
def BourgainChangFewProductsManySumsStmt : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
    ∀ (δ M ε : ℝ), 0 ≤ δ → (h : ℝ) * δ < (h : ℝ) - 1 → 0 < M → 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty → (0 : K) ∉ A →
        (((#(A * A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
          ((#(A / A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
        c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#(h • A) : ℝ)) ∧
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (δ M E : ℝ),
    0 ≤ δ → δ < 1 → 0 < M →
      ∃ (h : ℕ) (c : ℝ), 2 ≤ h ∧ 0 < c ∧ ∀ A : Finset K, A.Nonempty → (0 : K) ∉ A →
        (((#(A * A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
          ((#(A / A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
        c * (#A : ℝ) ^ E ≤ (#(h • A) : ℝ))

/-- **Theorem 2 (Dual Chang / Elekes–Ruzsa Polynomial-Doubling Few-Sums–Many-Products Conjecture
over ALL Number Fields `K`)**:
1. Sharp `h`-fold exponent: for every number field `K`, `h ≥ 2`, `δ ≥ 0` with `h * δ < h - 1`,
   `M > 0`, and `ε > 0`, there exists `c > 0` such that every nonempty `A ⊆ K` satisfying either
   `#(A + A) ≤ M * (#A)^(1 + δ)` or `#(A - A) ≤ M * (#A)^(1 + δ)` satisfies
   `c * (#A)^(h - ε) ≤ #(A ^ h)`.
2. Arbitrary power growth for any sub-quadratic doubling `0 ≤ δ < 1`: for every `E : ℝ`, there
   exist `h ≥ 2` and `c > 0` such that `c * (#A)^E ≤ #(A ^ h)`. -/
def FewSumsManyProductsStmt : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
    ∀ (δ M ε : ℝ), 0 ≤ δ → (h : ℝ) * δ < (h : ℝ) - 1 → 0 < M → 0 < ε →
      ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty →
        (((#(A + A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
          ((#(A - A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
        c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#(A ^ h) : ℝ)) ∧
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (δ M E : ℝ),
    0 ≤ δ → δ < 1 → 0 < M →
      ∃ (h : ℕ) (c : ℝ), 2 ≤ h ∧ 0 < c ∧ ∀ A : Finset K, A.Nonempty →
        (((#(A + A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
          ((#(A - A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
        c * (#A : ℝ) ^ E ≤ (#(A ^ h) : ℝ))

/-- **Theorem 3 (Complete Four-Way Difference–Ratio, Sum–Ratio, Difference–Product, and
Arbitrary-`ε` Number-Field `h`-Fold Sum–Product Conjectures over ALL Number Fields `K`)**:
for every number field `K` and every `ε > 0`:
1. There exists `c > 0` such that every nonempty `A ⊆ K` with `0 ∉ A` satisfies simultaneously:
   - `c * (#A)^(2 - ε) ≤ max #(A - A) #(A / A)` (Difference–Ratio)
   - `c * (#A)^(2 - ε) ≤ max #(A + A) #(A / A)` (Sum–Ratio)
   - `c * (#A)^(2 - ε) ≤ max #(A - A) #(A * A)` (Difference–Product)
2. For every `h ≥ 1`, there exists `c_h > 0` such that every nonempty `A ⊆ K` satisfies
   `c_h * (#A)^(h - ε) ≤ max #(h • A) #(A ^ h)`. -/
def FourWaySumDiffProdRatioStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (ε : ℝ), 0 < ε →
    (∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty → (0 : K) ∉ A →
      c * (#A : ℝ) ^ ((2 : ℝ) - ε) ≤ max (#(A - A) : ℝ) (#(A / A) : ℝ) ∧
      c * (#A : ℝ) ^ ((2 : ℝ) - ε) ≤ max (#(A + A) : ℝ) (#(A / A) : ℝ) ∧
      c * (#A : ℝ) ^ ((2 : ℝ) - ε) ≤ max (#(A - A) : ℝ) (#(A * A) : ℝ)) ∧
    (∀ h : ℕ, 1 ≤ h → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty →
      c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h • A) : ℝ) (#(A ^ h) : ℝ))

/-- **Theorem 4 (Unconditional Three-Set & Asymmetric Two-Set Sum–Product Theorem over ALL
Number Fields `K`, without Size Threshold)**:
for every number field `K` and every `ε > 0`, there exists `c > 0` such that for ALL nonempty
finite sets `A, B, C ⊆ K` with `0 ∉ A` and `0 ∉ C`:
`c * min (#A * #B) (#A * #C) * (max #A (max #B #C))^(-ε) ≤ max #(A + B) #(A * C)`. -/
def ThreeSetAsymptoticSumProductStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (ε : ℝ), 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ A B C : Finset K,
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) *
          ((max #A (max #B #C) : ℕ) : ℝ) ^ (-ε) ≤
        max (#(A + B) : ℝ) (#(A * C) : ℝ)

/-- **Theorem 5 (Erdős–Szemerédi / Elekes–Ruzsa `h`-Fold Product Expansion of Proper
`d`-Dimensional Generalized Arithmetic Progressions & 1D Arithmetic Progressions over ALL
Number Fields `K`)**:
1. For every `K`, `d ≥ 1`, `h ≥ 2`, `ε > 0`, there exists `c > 0` such that every proper
   `d`-dimensional GAP `P = gapFinset a₀ step L` (`0 < ∏ L_i`, `#P = ∏ L_i`) satisfies
   `c * (#P)^(h - ε) ≤ #(P ^ h)`.
2. For every `K`, `h ≥ 2`, `ε > 0`, there exists `c > 0` such that every 1D arithmetic progression
   `P = (Finset.range N).image (fun i => a₀ + i * s)` (`1 ≤ N`, `s ≠ 0`) satisfies
   `c * N^(h - ε) ≤ #(P ^ h)`. -/
def GAPMultiplicativeExpansionStmt : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (d h : ℕ), 1 ≤ d → 2 ≤ h →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (a₀ : K) (step : Fin d → K) (L : Fin d → ℕ),
        0 < ∏ i : Fin d, L i →
        #(gapFinset a₀ step L) = ∏ i : Fin d, L i →
          c * (#(gapFinset a₀ step L) : ℝ) ^ ((h : ℝ) - ε) ≤
            (#((gapFinset a₀ step L) ^ h) : ℝ)) ∧
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (a₀ s : K), 1 ≤ N → s ≠ 0 →
        c * (N : ℝ) ^ ((h : ℝ) - ε) ≤
          (#(((Finset.range N).image fun i : ℕ => a₀ + (i : K) * s) ^ h) : ℝ))

/-- **Theorem 6 (Dual `h`-Fold Sum Expansion of Proper `d`-Dimensional Generalized Geometric
Progressions & 1D Geometric Progressions over ALL Number Fields `K`)**:
1. For every `K`, `d ≥ 1`, `h ≥ 2`, `ε > 0`, there exists `c > 0` such that every proper
   `d`-dimensional GGP `G = ggpFinset a₀ ratio L` (`0 ∉ G`, `0 < ∏ L_i`, `#G = ∏ L_i`) satisfies
   `c * (#G)^(h - ε) ≤ #(h • G)`.
2. For every `K`, `h ≥ 2`, `ε > 0`, there exists `c > 0` such that every 1D geometric progression
   `G = (Finset.range N).image (fun i => a₀ * r ^ i)` (`1 ≤ N`, `a₀ ≠ 0`, `r ≠ 0`, `#G = N`)
   satisfies `c * N^(h - ε) ≤ #(h • G)`. -/
def GGPAdditiveExpansionStmt : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (d h : ℕ), 1 ≤ d → 2 ≤ h →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (a₀ : K) (ratio : Fin d → K) (L : Fin d → ℕ),
        (0 : K) ∉ ggpFinset a₀ ratio L →
        0 < ∏ i : Fin d, L i →
        #(ggpFinset a₀ ratio L) = ∏ i : Fin d, L i →
          c * (#(ggpFinset a₀ ratio L) : ℝ) ^ ((h : ℝ) - ε) ≤
            (#(h • ggpFinset a₀ ratio L) : ℝ)) ∧
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (a₀ r : K), 1 ≤ N → a₀ ≠ 0 → r ≠ 0 →
        #((Finset.range N).image fun i : ℕ => a₀ * r ^ i) = N →
          c * (N : ℝ) ^ ((h : ℝ) - ε) ≤
            (#(h • ((Finset.range N).image fun i : ℕ => a₀ * r ^ i)) : ℝ))

/-- **Theorem 7 (Characteristic-Zero Approximate Subring Dichotomy & Many Low-Multiplicity
`h`-Fold Sums/Products Trade-off over ALL Number Fields `K`)**:
1. No large approximate subrings in any number field `K`: for every `ε > 0` and `C > 0`, there
   exists `N₀ : ℕ` such that no finite `A ⊆ K` with `N₀ ≤ #A` satisfies both
   `#(A + A) ≤ C * (#A)^(2 - ε)` and `#(A * A) ≤ C * (#A)^(2 - ε)` (and when `0 ∉ A`, none
   satisfies both `#(A - A) ≤ C * (#A)^(2 - ε)` and `#(A / A) ≤ C * (#A)^(2 - ε)`).
2. Many low-multiplicity representations: for every `K`, `h ≥ 2`, and `ε > 0`, there exists
   `c > 0` such that every nonempty `A ⊆ K` has either at least `c * (#A)^(h - ε)` elements
   `s ∈ h • A` with `sumRepCount A h s ≤ (1 / c) * (#A)^ε`, or at least `c * (#A)^(h - ε)`
   elements `p ∈ A ^ h` with `prodRepCount A h p ≤ (1 / c) * (#A)^ε`. -/
def SubringObstructionAndLowRepCountStmt : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (ε C : ℝ), 0 < ε → 0 < C →
    ∃ N₀ : ℕ, ∀ A : Finset K, N₀ ≤ #A →
      ¬ (((#(A + A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε)) ∧
          ((#(A * A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε))) ∧
      ((0 : K) ∉ A →
        ¬ (((#(A - A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε)) ∧
            ((#(A / A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε))))) ∧
  (∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty →
      c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤
        (#((h • A).filter fun s => (sumRepCount A h s : ℝ) ≤ (1 / c) * (#A : ℝ) ^ ε) : ℝ) ∨
      c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤
        (#((A ^ h).filter fun p => (prodRepCount A h p : ℝ) ≤ (1 / c) * (#A : ℝ) ^ ε) : ℝ))

end M19
