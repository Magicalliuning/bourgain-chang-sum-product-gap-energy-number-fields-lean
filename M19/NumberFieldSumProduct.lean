import Mathlib
import Theorems.SumProduct
import M19.Statement

/-!
# Additive–Multiplicative Combinatorics over Arbitrary Number Fields `K` (`M19.NumberFieldSumProduct`)

Combines `lsernau/abc-lean`'s `Theorems.erdos_szemeredi_explicit` and
`Theorems.erdos_szemeredi_three_sets` with Mathlib's `Finset.pluennecke_ruzsa_inequality_*` to
prove all seven theorems in `M19.Statement`:

1. `unconditional_bourgain_chang_few_products_many_sums` (`BourgainChangFewProductsManySumsStmt`)
2. `unconditional_few_sums_many_products` (`FewSumsManyProductsStmt`)
3. `unconditional_four_way_sum_diff_prod_ratio` (`FourWaySumDiffProdRatioStmt`)
4. `unconditional_three_set_asymptotic_sum_product` (`ThreeSetAsymptoticSumProductStmt`)
5. `unconditional_gap_multiplicative_expansion` (`GAPMultiplicativeExpansionStmt`)
6. `unconditional_ggp_additive_expansion` (`GGPAdditiveExpansionStmt`)
7. `unconditional_subring_obstruction_and_low_rep_count` (`SubringObstructionAndLowRepCountStmt`)
-/

open Finset Module Real
open scoped BigOperators Pointwise

noncomputable section

namespace M19

/-! ### 1. Number-Field `h`-Fold Sum–Product & Plünnecke–Ruzsa Wrappers -/

private lemma card_nsmul_pos {K : Type*} [AddCommMonoid K] [DecidableEq K]
    {A : Finset K} (hA : A.Nonempty) (h : ℕ) : (1 : ℝ) ≤ (#(h • A) : ℝ) := by
  have hne : (h • A).Nonempty := by
    induction h with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + b, by rw [succ_nsmul']; exact Finset.add_mem_add ha hb⟩
  exact_mod_cast hne.card_pos

private lemma card_pow_pos {K : Type*} [CommMonoid K] [DecidableEq K]
    {A : Finset K} (hA : A.Nonempty) (h : ℕ) : (1 : ℝ) ≤ (#(A ^ h) : ℝ) := by
  have hne : (A ^ h).Nonempty := by
    induction h with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := ih
      exact ⟨a * b, by rw [pow_succ']; exact Finset.mul_mem_mul ha hb⟩
  exact_mod_cast hne.card_pos

private lemma erdos_szemeredi_nf (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (h : ℕ) (hh : 1 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty →
      c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := by
  let n : ℕ := Nat.ceil (1 / ε)
  have hε_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : 1 / ε < (n : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h3 : 1 < ((n : ℝ) + 1) * ε := by
      have := (div_lt_iff₀ hε).mp h2
      linarith
    linarith
  let T : ℝ := max 1 (Growth.tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) : ℝ)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨1 / T, by positivity, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hexp : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  have hmain := Theorems.erdos_szemeredi_explicit hh n hA
  rw [Nat.cast_max] at hmain
  have hT_ge : (Growth.tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) : ℝ) ≤ T :=
    le_max_right 1 _
  have hmax_nn : (0 : ℝ) ≤ max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := by positivity
  have hchain : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ T * max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := by
    calc (#A : ℝ) ^ ((h : ℝ) - ε)
        ≤ (#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) := hexp
      _ ≤ (Growth.tower 9 (700 * h ^ 2 * (n + 1) + finrank ℚ K + 1) : ℝ) *
            max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := hmain
      _ ≤ T * max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := mul_le_mul_of_nonneg_right hT_ge hmax_nn
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hT_pos]
  linarith

private lemma image_coeHom_pow {K : Type*} [Field K] [DecidableEq K] (U : Finset Kˣ) (h : ℕ) :
    (U ^ h).image (Units.coeHom K) = (U.image (Units.coeHom K)) ^ h := by
  induction h with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x
    simp [Finset.mem_one]
  | succ k ih =>
    rw [pow_succ', pow_succ', Finset.image_mul, ih]

private lemma image_coeHom_div {K : Type*} [Field K] [DecidableEq K] (U V : Finset Kˣ) :
    (U / V).image (Units.coeHom K) = U.image (Units.coeHom K) / V.image (Units.coeHom K) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_div]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, by simp [Units.coeHom_apply]⟩
  · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u / v, ⟨u, hu, v, hv, rfl⟩, by simp [Units.coeHom_apply]⟩

private lemma card_pow_le_of_mul_or_div {K : Type*} [Field K] [DecidableEq K]
    {A : Finset K} (hA : A.Nonempty) (h0 : (0 : K) ∉ A) (h : ℕ) {M δ : ℝ}
    (_hM : 0 < M)
    (hdb : ((#(A * A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
      ((#(A / A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) :
    (#(A ^ h) : ℝ) ≤ M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
  let Au : Finset Kˣ := A.attach.image fun a => Units.mk0 a.1 (fun hz => h0 (hz ▸ a.2))
  have himg : Au.image (Units.coeHom K) = A := by
    ext x
    simp only [Au, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
    · intro hx; exact ⟨Units.mk0 x (fun hz => h0 (hz ▸ hx)), ⟨x, hx, rfl⟩, rfl⟩
  have hinj : Function.Injective (Units.coeHom K) := fun u v huv => Units.ext huv
  have hcard_Au : #Au = #A := by
    rw [← himg, Finset.card_image_of_injective Au hinj]
  have hAu_ne : Au.Nonempty := Finset.card_pos.mp (hcard_Au ▸ hA.card_pos)
  have hcard_pow : #(Au ^ h) = #(A ^ h) := by
    rw [← himg, ← image_coeHom_pow, Finset.card_image_of_injective _ hinj]
  have hcard_mul : #(Au * Au) = #(A * A) := by
    rw [← himg, ← Finset.image_mul (Units.coeHom K), Finset.card_image_of_injective _ hinj]
  have hcard_div : #(Au / Au) = #(A / A) := by
    rw [← himg, ← image_coeHom_div, Finset.card_image_of_injective _ hinj]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hA_1add : (#A : ℝ) ^ (1 + δ) = (#A : ℝ) * (#A : ℝ) ^ δ := by
    rw [Real.rpow_add hA_pos, Real.rpow_one]
  have hbase_le : ∀ {S : Finset Kˣ}, (#S : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ) →
      ((#S : ℝ) / (#Au : ℝ)) ^ h * (#Au : ℝ) ≤ M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
    intro S hS
    rw [hcard_Au]
    have hq : (#S : ℝ) / (#A : ℝ) ≤ M * (#A : ℝ) ^ δ := by
      rw [div_le_iff₀ hA_pos]
      calc (#S : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ) := hS
        _ = M * (#A : ℝ) ^ δ * (#A : ℝ) := by rw [hA_1add]; ring
    have hpow : ((#S : ℝ) / (#A : ℝ)) ^ h ≤ (M * (#A : ℝ) ^ δ) ^ h :=
      pow_le_pow_left₀ (by positivity) hq h
    calc ((#S : ℝ) / (#A : ℝ)) ^ h * (#A : ℝ)
        ≤ (M * (#A : ℝ) ^ δ) ^ h * (#A : ℝ) := mul_le_mul_of_nonneg_right hpow hA_pos.le
      _ = M ^ h * ((#A : ℝ) ^ δ) ^ h * (#A : ℝ) := by rw [mul_pow]
      _ = M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((#A : ℝ) ^ δ) h, ← Real.rpow_mul hA_pos.le,
              mul_comm δ (h : ℝ), mul_assoc, Real.rpow_add hA_pos, Real.rpow_one,
              mul_comm (#A : ℝ)]
  rcases hdb with hmul | hdiv
  · have hpr : (#(Au ^ h) : ℝ) ≤ ((#(Au * Au) : ℝ) / (#Au : ℝ)) ^ h * (#Au : ℝ) := by
      have hq := Finset.pluennecke_ruzsa_inequality_pow_mul hAu_ne Au h
      have hr : ((#(Au ^ h) : ℚ≥0) : ℝ) ≤ (((#(Au * Au) / #Au : ℚ≥0) ^ h * #Au : ℚ≥0) : ℝ) :=
        NNRat.cast_le.mpr hq
      simpa using hr
    rw [hcard_pow] at hpr
    exact hpr.trans (hbase_le (by rw [hcard_mul]; exact hmul))
  · have hpr : (#(Au ^ h) : ℝ) ≤ ((#(Au / Au) : ℝ) / (#Au : ℝ)) ^ h * (#Au : ℝ) := by
      have hq := Finset.pluennecke_ruzsa_inequality_pow_div hAu_ne Au h
      have hr : ((#(Au ^ h) : ℚ≥0) : ℝ) ≤ (((#(Au / Au) / #Au : ℚ≥0) ^ h * #Au : ℚ≥0) : ℝ) :=
        NNRat.cast_le.mpr hq
      simpa using hr
    rw [hcard_pow] at hpr
    exact hpr.trans (hbase_le (by rw [hcard_div]; exact hdiv))

private lemma card_nsmul_le_of_add_or_sub {K : Type*} [Field K] [DecidableEq K]
    {A : Finset K} (hA : A.Nonempty) (h : ℕ) {M δ : ℝ}
    (hdb : ((#(A + A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
      ((#(A - A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) :
    (#(h • A) : ℝ) ≤ M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hA_1add : (#A : ℝ) ^ (1 + δ) = (#A : ℝ) * (#A : ℝ) ^ δ := by
    rw [Real.rpow_add hA_pos, Real.rpow_one]
  have hbase_le : ∀ {S : Finset K}, (#S : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ) →
      ((#S : ℝ) / (#A : ℝ)) ^ h * (#A : ℝ) ≤ M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
    intro S hS
    have hq : (#S : ℝ) / (#A : ℝ) ≤ M * (#A : ℝ) ^ δ := by
      rw [div_le_iff₀ hA_pos]
      calc (#S : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ) := hS
        _ = M * (#A : ℝ) ^ δ * (#A : ℝ) := by rw [hA_1add]; ring
    have hpow : ((#S : ℝ) / (#A : ℝ)) ^ h ≤ (M * (#A : ℝ) ^ δ) ^ h :=
      pow_le_pow_left₀ (by positivity) hq h
    calc ((#S : ℝ) / (#A : ℝ)) ^ h * (#A : ℝ)
        ≤ (M * (#A : ℝ) ^ δ) ^ h * (#A : ℝ) := mul_le_mul_of_nonneg_right hpow hA_pos.le
      _ = M ^ h * ((#A : ℝ) ^ δ) ^ h * (#A : ℝ) := by rw [mul_pow]
      _ = M ^ h * (#A : ℝ) ^ (1 + (h : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((#A : ℝ) ^ δ) h, ← Real.rpow_mul hA_pos.le,
              mul_comm δ (h : ℝ), mul_assoc, Real.rpow_add hA_pos, Real.rpow_one,
              mul_comm (#A : ℝ)]
  rcases hdb with hadd | hsub
  · have hpr : (#(h • A) : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ h * (#A : ℝ) := by
      have hq := Finset.pluennecke_ruzsa_inequality_nsmul_add hA A h
      have hr : ((#(h • A) : ℚ≥0) : ℝ) ≤ (((#(A + A) / #A : ℚ≥0) ^ h * #A : ℚ≥0) : ℝ) :=
        NNRat.cast_le.mpr hq
      simpa using hr
    exact hpr.trans (hbase_le hadd)
  · have hpr : (#(h • A) : ℝ) ≤ ((#(A - A) : ℝ) / (#A : ℝ)) ^ h * (#A : ℝ) := by
      have hq := Finset.pluennecke_ruzsa_inequality_nsmul_sub hA A h
      have hr : ((#(h • A) : ℚ≥0) : ℝ) ≤ (((#(A - A) / #A : ℚ≥0) ^ h * #A : ℚ≥0) : ℝ) :=
        NNRat.cast_le.mpr hq
      simpa using hr
    exact hpr.trans (hbase_le hsub)

/-! ### 2. Theorems 1–2: Bourgain–Chang Few-Products–Many-Sums & Few-Sums–Many-Products -/

theorem unconditional_bourgain_chang_few_products_many_sums :
    BourgainChangFewProductsManySumsStmt := by
  have hpart1 : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
      ∀ (δ M ε : ℝ), 0 ≤ δ → (h : ℝ) * δ < (h : ℝ) - 1 → 0 < M → 0 < ε →
        ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty → (0 : K) ∉ A →
          (((#(A * A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
            ((#(A / A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
          c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#(h • A) : ℝ) := by
    intro K _ _ _ h hh δ M ε _ hδ hM hε
    let ε' : ℝ := min ε (((h : ℝ) - 1 - (h : ℝ) * δ) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    let gap : ℝ := ((h : ℝ) - ε') - (1 + (h : ℝ) * δ)
    have hgap_pos : 0 < gap := by
      have : ε' ≤ ((h : ℝ) - 1 - (h : ℝ) * δ) / 2 := min_le_right _ _
      dsimp only [gap]; linarith
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := erdos_szemeredi_nf K h (by omega) ε' hε'_pos
    let R : ℝ := max 1 (M ^ h / c₀)
    have hR_ge1 : (1 : ℝ) ≤ R := le_max_left _ _
    let N₁ : ℝ := R ^ (1 / gap) + 1
    have hN₁_ge1 : (1 : ℝ) ≤ N₁ := by
      have h1 : (0 : ℝ) ≤ R ^ (1 / gap) := Real.rpow_nonneg (by linarith) _
      dsimp only [N₁]; linarith
    let c : ℝ := min c₀ (1 / N₁ ^ h)
    have hc_pos : 0 < c := lt_min hc₀_pos (by positivity)
    refine ⟨c, hc_pos, fun A hA h0 hdb => ?_⟩
    have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
    have hA_pos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le zero_lt_one hA1
    by_cases hsmall : (#A : ℝ) ≤ N₁
    · have hpow_le : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ N₁ ^ h := by
        calc (#A : ℝ) ^ ((h : ℝ) - ε)
            ≤ (#A : ℝ) ^ (h : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
          _ = (#A : ℝ) ^ h := Real.rpow_natCast _ _
          _ ≤ N₁ ^ h := pow_le_pow_left₀ hA_pos.le hsmall h
      have hc_le : c ≤ 1 / N₁ ^ h := min_le_right _ _
      calc c * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ (1 / N₁ ^ h) * N₁ ^ h :=
            mul_le_mul hc_le hpow_le (Real.rpow_nonneg hA_pos.le _) (by positivity)
        _ = 1 := by field_simp [(pow_pos (lt_of_lt_of_le zero_lt_one hN₁_ge1) h).ne']
        _ ≤ (#(h • A) : ℝ) := card_nsmul_pos hA h
    · push Not at hsmall
      have hpow_ub := card_pow_le_of_mul_or_div hA h0 h hM hdb
      have hA_gt_R : R ^ (1 / gap) < (#A : ℝ) := by dsimp only [N₁] at hsmall; linarith
      have hR_lt_Agap : R < (#A : ℝ) ^ gap := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hA_gt_R hgap_pos
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hgap_pos.ne', Real.rpow_one] at h1
        exact h1
      have hratio_lt : M ^ h / c₀ < (#A : ℝ) ^ gap := lt_of_le_of_lt (le_max_right _ _) hR_lt_Agap
      have hMh_lt : M ^ h < c₀ * (#A : ℝ) ^ gap := by
        have := (div_lt_iff₀ hc₀_pos).mp hratio_lt; linarith
      have hpow_strict : (#(A ^ h) : ℝ) < c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') := by
        have hmul := mul_lt_mul_of_pos_right hMh_lt (Real.rpow_pos_of_pos hA_pos (1 + (h : ℝ) * δ))
        have hmerge : (#A : ℝ) ^ gap * (#A : ℝ) ^ (1 + (h : ℝ) * δ) = (#A : ℝ) ^ ((h : ℝ) - ε') := by
          rw [← Real.rpow_add hA_pos]; congr 1; dsimp only [gap]; ring
        rw [mul_assoc, hmerge] at hmul
        exact lt_of_le_of_lt hpow_ub hmul
      have hmax := hc₀ A hA
      have hsum_ge : c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') ≤ (#(h • A) : ℝ) := by
        rcases le_max_iff.mp hmax with h1 | h2
        · exact h1
        · exact absurd h2 (not_le_of_gt hpow_strict)
      calc c * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') :=
            mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))
              (Real.rpow_nonneg hA_pos.le _) hc₀_pos.le
        _ ≤ (#(h • A) : ℝ) := hsum_ge
  refine ⟨hpart1, fun K _ _ _ δ M E hδ_nn hδ_lt1 hM => ?_⟩
  let h : ℕ := max 2 (max (Nat.ceil (1 / (1 - δ)) + 1) (Nat.ceil (max 0 E) + 1))
  have hh2 : 2 ≤ h := le_max_left 2 _
  have h1mδ : 0 < 1 - δ := by linarith
  have hh_δ : (h : ℝ) * δ < (h : ℝ) - 1 := by
    have h1 : Nat.ceil (1 / (1 - δ)) + 1 ≤ h :=
      (le_max_left _ _).trans (le_max_right 2 _)
    have h2 : 1 / (1 - δ) < (h : ℝ) := by
      have hceil : 1 / (1 - δ) ≤ (Nat.ceil (1 / (1 - δ)) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (1 / (1 - δ)) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
      linarith
    have h3 : 1 < (h : ℝ) * (1 - δ) := by
      have := (div_lt_iff₀ h1mδ).mp h2; linarith
    linarith
  have hE_le : E ≤ (h : ℝ) - (1 / 2 : ℝ) := by
    have h1 : Nat.ceil (max 0 E) + 1 ≤ h := (le_max_right _ _).trans (le_max_right 2 _)
    have h2 : max 0 E ≤ (Nat.ceil (max 0 E) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max 0 E) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
    have h4 : E ≤ max 0 E := le_max_right 0 E
    linarith
  obtain ⟨c, hc_pos, hc⟩ := hpart1 K h hh2 δ M (1 / 2) hδ_nn hh_δ hM (by norm_num)
  refine ⟨h, c, hh2, hc_pos, fun A hA h0 hdb => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  calc c * (#A : ℝ) ^ E
      ≤ c * (#A : ℝ) ^ ((h : ℝ) - (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hE_le) hc_pos.le
    _ ≤ (#(h • A) : ℝ) := hc A hA h0 hdb

theorem unconditional_few_sums_many_products : FewSumsManyProductsStmt := by
  have hpart1 : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (h : ℕ), 2 ≤ h →
      ∀ (δ M ε : ℝ), 0 ≤ δ → (h : ℝ) * δ < (h : ℝ) - 1 → 0 < M → 0 < ε →
        ∃ c : ℝ, 0 < c ∧ ∀ A : Finset K, A.Nonempty →
          (((#(A + A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ)) ∨
            ((#(A - A) : ℝ) ≤ M * (#A : ℝ) ^ (1 + δ))) →
          c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ (#(A ^ h) : ℝ) := by
    intro K _ _ _ h hh δ M ε _ hδ hM hε
    let ε' : ℝ := min ε (((h : ℝ) - 1 - (h : ℝ) * δ) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    let gap : ℝ := ((h : ℝ) - ε') - (1 + (h : ℝ) * δ)
    have hgap_pos : 0 < gap := by
      have : ε' ≤ ((h : ℝ) - 1 - (h : ℝ) * δ) / 2 := min_le_right _ _
      dsimp only [gap]; linarith
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := erdos_szemeredi_nf K h (by omega) ε' hε'_pos
    let R : ℝ := max 1 (M ^ h / c₀)
    have hR_ge1 : (1 : ℝ) ≤ R := le_max_left _ _
    let N₁ : ℝ := R ^ (1 / gap) + 1
    have hN₁_ge1 : (1 : ℝ) ≤ N₁ := by
      have h1 : (0 : ℝ) ≤ R ^ (1 / gap) := Real.rpow_nonneg (by linarith) _
      dsimp only [N₁]; linarith
    let c : ℝ := min c₀ (1 / N₁ ^ h)
    have hc_pos : 0 < c := lt_min hc₀_pos (by positivity)
    refine ⟨c, hc_pos, fun A hA hdb => ?_⟩
    have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
    have hA_pos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le zero_lt_one hA1
    by_cases hsmall : (#A : ℝ) ≤ N₁
    · have hpow_le : (#A : ℝ) ^ ((h : ℝ) - ε) ≤ N₁ ^ h := by
        calc (#A : ℝ) ^ ((h : ℝ) - ε)
            ≤ (#A : ℝ) ^ (h : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
          _ = (#A : ℝ) ^ h := Real.rpow_natCast _ _
          _ ≤ N₁ ^ h := pow_le_pow_left₀ hA_pos.le hsmall h
      have hc_le : c ≤ 1 / N₁ ^ h := min_le_right _ _
      calc c * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ (1 / N₁ ^ h) * N₁ ^ h :=
            mul_le_mul hc_le hpow_le (Real.rpow_nonneg hA_pos.le _) (by positivity)
        _ = 1 := by field_simp [(pow_pos (lt_of_lt_of_le zero_lt_one hN₁_ge1) h).ne']
        _ ≤ (#(A ^ h) : ℝ) := card_pow_pos hA h
    · push Not at hsmall
      have hsum_ub := card_nsmul_le_of_add_or_sub hA h hdb
      have hA_gt_R : R ^ (1 / gap) < (#A : ℝ) := by dsimp only [N₁] at hsmall; linarith
      have hR_lt_Agap : R < (#A : ℝ) ^ gap := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hA_gt_R hgap_pos
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hgap_pos.ne', Real.rpow_one] at h1
        exact h1
      have hratio_lt : M ^ h / c₀ < (#A : ℝ) ^ gap := lt_of_le_of_lt (le_max_right _ _) hR_lt_Agap
      have hMh_lt : M ^ h < c₀ * (#A : ℝ) ^ gap := by
        have := (div_lt_iff₀ hc₀_pos).mp hratio_lt; linarith
      have hsum_strict : (#(h • A) : ℝ) < c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') := by
        have hmul := mul_lt_mul_of_pos_right hMh_lt (Real.rpow_pos_of_pos hA_pos (1 + (h : ℝ) * δ))
        have hmerge : (#A : ℝ) ^ gap * (#A : ℝ) ^ (1 + (h : ℝ) * δ) = (#A : ℝ) ^ ((h : ℝ) - ε') := by
          rw [← Real.rpow_add hA_pos]; congr 1; dsimp only [gap]; ring
        rw [mul_assoc, hmerge] at hmul
        exact lt_of_le_of_lt hsum_ub hmul
      have hmax := hc₀ A hA
      have hprod_ge : c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') ≤ (#(A ^ h) : ℝ) := by
        rcases le_max_iff.mp hmax with h1 | h2
        · exact absurd h1 (not_le_of_gt hsum_strict)
        · exact h2
      calc c * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ c₀ * (#A : ℝ) ^ ((h : ℝ) - ε') :=
            mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))
              (Real.rpow_nonneg hA_pos.le _) hc₀_pos.le
        _ ≤ (#(A ^ h) : ℝ) := hprod_ge
  refine ⟨hpart1, fun K _ _ _ δ M E hδ_nn hδ_lt1 hM => ?_⟩
  let h : ℕ := max 2 (max (Nat.ceil (1 / (1 - δ)) + 1) (Nat.ceil (max 0 E) + 1))
  have hh2 : 2 ≤ h := le_max_left 2 _
  have h1mδ : 0 < 1 - δ := by linarith
  have hh_δ : (h : ℝ) * δ < (h : ℝ) - 1 := by
    have h1 : Nat.ceil (1 / (1 - δ)) + 1 ≤ h :=
      (le_max_left _ _).trans (le_max_right 2 _)
    have h2 : 1 / (1 - δ) < (h : ℝ) := by
      have hceil : 1 / (1 - δ) ≤ (Nat.ceil (1 / (1 - δ)) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (1 / (1 - δ)) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
      linarith
    have h3 : 1 < (h : ℝ) * (1 - δ) := by
      have := (div_lt_iff₀ h1mδ).mp h2; linarith
    linarith
  have hE_le : E ≤ (h : ℝ) - (1 / 2 : ℝ) := by
    have h1 : Nat.ceil (max 0 E) + 1 ≤ h := (le_max_right _ _).trans (le_max_right 2 _)
    have h2 : max 0 E ≤ (Nat.ceil (max 0 E) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max 0 E) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
    have h4 : E ≤ max 0 E := le_max_right 0 E
    linarith
  obtain ⟨c, hc_pos, hc⟩ := hpart1 K h hh2 δ M (1 / 2) hδ_nn hh_δ hM (by norm_num)
  refine ⟨h, c, hh2, hc_pos, fun A hA hdb => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  calc c * (#A : ℝ) ^ E
      ≤ c * (#A : ℝ) ^ ((h : ℝ) - (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hE_le) hc_pos.le
    _ ≤ (#(A ^ h) : ℝ) := hc A hA hdb

/-! ### 3. Theorems 3–4: Three-Set & Four-Way Sum/Difference/Product/Ratio Conjectures -/

theorem unconditional_three_set_asymptotic_sum_product : ThreeSetAsymptoticSumProductStmt := by
  intro K _ _ _ ε hε
  let n : ℕ := Nat.ceil (1 / ε)
  have hε_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : 1 / ε < (n : ℝ) + 1 := by linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h3 : 1 < ((n : ℝ) + 1) * ε := by
      have := (div_lt_iff₀ hε).mp h2; linarith
    linarith
  let T : ℕ := max 1 (Growth.tower 9 (700 * (n + 1) + finrank ℚ K))
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_max_left 1 _
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one hT_ge1
  let c : ℝ := 1 / (T : ℝ) ^ 2
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (pow_pos hT_pos 2)]
    exact one_le_pow₀ hT_ge1
  refine ⟨c, hc_pos, fun A B C hA hB hC h0A h0C => ?_⟩
  let N : ℕ := max #A (max #B #C)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := le_trans hA.card_pos (le_max_left _ _)
    exact_mod_cast this
  have hmin_nn : 0 ≤ min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) := by positivity
  have hNpow_nn : 0 ≤ (N : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  by_cases hlarge : T ≤ N
  · have htower : Growth.tower 9 (700 * (n + 1) + finrank ℚ K) ≤ N :=
      (le_max_right 1 _).trans hlarge
    have h3 := Theorems.erdos_szemeredi_three_sets n hA hB hC h0A h0C
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) htower
    have hpow_le : (N : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rcases h3 with hadd | hmul
    · have h1 : c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-ε) ≤
          (#(A + B) : ℝ) := by
        calc c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-ε)
            ≤ 1 * ((#A : ℝ) * (#B : ℝ)) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) := by
              have hleft := mul_le_mul hc_le1 (min_le_left _ _) hmin_nn zero_le_one
              exact mul_le_mul hleft hpow_le hNpow_nn (by positivity)
          _ = (#A : ℝ) * (#B : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) := by ring
          _ ≤ (#(A + B) : ℝ) := hadd.le
      exact h1.trans (le_max_left _ _)
    · have h1 : c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-ε) ≤
          (#(A * C) : ℝ) := by
        calc c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-ε)
            ≤ 1 * ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) := by
              have hleft := mul_le_mul hc_le1 (min_le_right _ _) hmin_nn zero_le_one
              exact mul_le_mul hleft hpow_le hNpow_nn (by positivity)
          _ = (#A : ℝ) * (#C : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) := by ring
          _ ≤ (#(A * C) : ℝ) := hmul.le
      exact h1.trans (le_max_right _ _)
  · push Not at hlarge
    have hA_le : (#A : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_left _ _).trans hlarge.le
    have hB_le : (#B : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge.le
    have hmin_le : min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) ≤ (T : ℝ) ^ 2 := by
      refine (min_le_left _ _).trans ?_
      rw [sq]
      exact mul_le_mul hA_le hB_le (Nat.cast_nonneg _) hT_pos.le
    have hNpow_le1 : (N : ℝ) ^ (-ε) ≤ 1 := by
      calc (N : ℝ) ^ (-ε) ≤ (N : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hAB_ge1 : (1 : ℝ) ≤ (#(A + B) : ℝ) := by
      obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
      have hne : (A + B).Nonempty := ⟨a + b, Finset.add_mem_add ha hb⟩
      exact_mod_cast hne.card_pos
    calc c * min ((#A : ℝ) * (#B : ℝ)) ((#A : ℝ) * (#C : ℝ)) * (N : ℝ) ^ (-ε)
        ≤ c * (T : ℝ) ^ 2 * 1 := by
          have h1 := mul_le_mul_of_nonneg_left hmin_le hc_pos.le
          exact mul_le_mul h1 hNpow_le1 hNpow_nn (by positivity)
      _ = 1 := by dsimp only [c]; field_simp [hT_pos.ne']
      _ ≤ (#(A + B) : ℝ) := hAB_ge1
      _ ≤ max (#(A + B) : ℝ) (#(A * C) : ℝ) := le_max_left _ _

theorem unconditional_four_way_sum_diff_prod_ratio : FourWaySumDiffProdRatioStmt := by
  intro K _ _ _ ε hε
  refine ⟨?_, fun h hh => erdos_szemeredi_nf K h hh ε hε⟩
  obtain ⟨c, hc_pos, hc⟩ := unconditional_three_set_asymptotic_sum_product K ε hε
  refine ⟨c, hc_pos, fun A hA h0A => ?_⟩
  have hnegA_ne : (-A).Nonempty := hA.neg
  have hinvA_ne : A⁻¹.Nonempty := hA.inv
  have h0invA : (0 : K) ∉ A⁻¹ := by
    simp only [Finset.mem_inv]
    rintro ⟨y, hy, hy0⟩
    exact h0A (inv_eq_zero.mp hy0 ▸ hy)
  have hcard_neg : #(-A) = #A := Finset.card_neg A
  have hcard_inv : #A⁻¹ = #A := Finset.card_inv A
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have hlhs_eq : c * min ((#A : ℝ) * (#A : ℝ)) ((#A : ℝ) * (#A : ℝ)) *
      ((max #A (max #A #A) : ℕ) : ℝ) ^ (-ε) = c * (#A : ℝ) ^ ((2 : ℝ) - ε) := by
    simp only [min_self, max_self]
    rw [mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hA_pos, sub_eq_add_neg]
  have h1 := hc A (-A) A⁻¹ hA hnegA_ne hinvA_ne h0A h0invA
  have h2 := hc A A A⁻¹ hA hA hinvA_ne h0A h0invA
  have h3 := hc A (-A) A hA hnegA_ne hA h0A h0A
  rw [hcard_neg, hcard_inv, hlhs_eq, ← sub_eq_add_neg, ← div_eq_mul_inv] at h1
  rw [hcard_inv, hlhs_eq, ← div_eq_mul_inv] at h2
  rw [hcard_neg, hlhs_eq, ← sub_eq_add_neg] at h3
  exact ⟨h1, h2, h3⟩

/-! ### 4. Theorems 5–6: `h`-Fold Expansion of Generalized APs & Generalized GPs -/

private lemma card_gapFinset_add_le {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (a₀ : K) (step : Fin d → K) (L : Fin d → ℕ) :
    #(gapFinset a₀ step L + gapFinset a₀ step L) ≤ 2 ^ d * ∏ i : Fin d, L i := by
  let box2 : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d => Finset.range (2 * L i)
  have hsub : gapFinset a₀ step L + gapFinset a₀ step L ⊆
      box2.image fun k => (a₀ + a₀) + ∑ i : Fin d, (k i : K) * step i := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨fun i => n i + m i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have hni := Finset.mem_range.mp (Fintype.mem_piFinset.mp hn i)
      have hmi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm i)
      omega
    · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
  calc #(gapFinset a₀ step L + gapFinset a₀ step L)
      ≤ #(box2.image fun k => (a₀ + a₀) + ∑ i : Fin d, (k i : K) * step i) :=
        Finset.card_le_card hsub
    _ ≤ #box2 := Finset.card_image_le
    _ = ∏ i : Fin d, (2 * L i) := by
          simp only [box2, Fintype.card_piFinset, Finset.card_range]
    _ = (∏ _i : Fin d, 2) * ∏ i : Fin d, L i := Finset.prod_mul_distrib
    _ = 2 ^ d * ∏ i : Fin d, L i := by simp

private lemma card_ggpFinset_mul_le {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (a₀ : K) (ratio : Fin d → K) (L : Fin d → ℕ) :
    #(ggpFinset a₀ ratio L * ggpFinset a₀ ratio L) ≤ 2 ^ d * ∏ i : Fin d, L i := by
  let box2 : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d => Finset.range (2 * L i)
  have hsub : ggpFinset a₀ ratio L * ggpFinset a₀ ratio L ⊆
      box2.image fun k => (a₀ * a₀) * ∏ i : Fin d, (ratio i) ^ (k i) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨fun i => n i + m i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have hni := Finset.mem_range.mp (Fintype.mem_piFinset.mp hn i)
      have hmi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm i)
      omega
    · simp only [pow_add, Finset.prod_mul_distrib]
      ring
  calc #(ggpFinset a₀ ratio L * ggpFinset a₀ ratio L)
      ≤ #(box2.image fun k => (a₀ * a₀) * ∏ i : Fin d, (ratio i) ^ (k i)) :=
        Finset.card_le_card hsub
    _ ≤ #box2 := Finset.card_image_le
    _ = ∏ i : Fin d, (2 * L i) := by
          simp only [box2, Fintype.card_piFinset, Finset.card_range]
    _ = (∏ _i : Fin d, 2) * ∏ i : Fin d, L i := Finset.prod_mul_distrib
    _ = 2 ^ d * ∏ i : Fin d, L i := by simp

theorem unconditional_gap_multiplicative_expansion : GAPMultiplicativeExpansionStmt := by
  have hpart1 : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (d h : ℕ), 1 ≤ d → 2 ≤ h →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ (a₀ : K) (step : Fin d → K) (L : Fin d → ℕ),
          0 < ∏ i : Fin d, L i →
          #(gapFinset a₀ step L) = ∏ i : Fin d, L i →
            c * (#(gapFinset a₀ step L) : ℝ) ^ ((h : ℝ) - ε) ≤
              (#((gapFinset a₀ step L) ^ h) : ℝ) := by
    intro K _ _ _ d h _ hh ε hε
    have hh_gt1 : (h : ℝ) * (0 : ℝ) < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    obtain ⟨c, hc_pos, hc⟩ :=
      unconditional_few_sums_many_products.1 K h hh 0 ((2 : ℝ) ^ d) ε le_rfl hh_gt1 (by positivity) hε
    refine ⟨c, hc_pos, fun a₀ step L hL_pos hproper => ?_⟩
    have hP_ne : (gapFinset a₀ step L).Nonempty := Finset.card_pos.mp (hproper ▸ hL_pos)
    have hdb : (#(gapFinset a₀ step L + gapFinset a₀ step L) : ℝ) ≤
        (2 : ℝ) ^ d * (#(gapFinset a₀ step L) : ℝ) ^ ((1 : ℝ) + 0) := by
      rw [add_zero, Real.rpow_one, hproper]
      have h1 := card_gapFinset_add_le a₀ step L
      exact_mod_cast h1
    exact hc (gapFinset a₀ step L) hP_ne (Or.inl hdb)
  refine ⟨hpart1, fun K _ _ _ h hh ε hε => ?_⟩
  obtain ⟨c, hc_pos, hc⟩ := hpart1 K 1 h le_rfl hh ε hε
  refine ⟨c, hc_pos, fun N a₀ s hN hs => ?_⟩
  have h1d_eq : gapFinset a₀ (fun _ : Fin 1 => s) (fun _ : Fin 1 => N) =
      (Finset.range N).image fun i : ℕ => a₀ + (i : K) * s := by
    ext x
    simp only [gapFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_one]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f 0, hf 0, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun _ => i, fun _ => hi, rfl⟩
  have hinj : Function.Injective (fun i : ℕ => a₀ + (i : K) * s) := fun i j hij => by
    have h1 : (i : K) * s = (j : K) * s := add_left_cancel hij
    exact Nat.cast_injective (mul_right_cancel₀ hs h1)
  have hcard : #((Finset.range N).image fun i : ℕ => a₀ + (i : K) * s) = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hprod : ∏ _i : Fin 1, N = N := by simp
  have hres := hc a₀ (fun _ : Fin 1 => s) (fun _ : Fin 1 => N) (by rw [hprod]; omega)
    (by rw [h1d_eq, hcard, hprod])
  rwa [h1d_eq, hcard] at hres

theorem unconditional_ggp_additive_expansion : GGPAdditiveExpansionStmt := by
  have hpart1 : ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (d h : ℕ), 1 ≤ d → 2 ≤ h →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ (a₀ : K) (ratio : Fin d → K) (L : Fin d → ℕ),
          (0 : K) ∉ ggpFinset a₀ ratio L →
          0 < ∏ i : Fin d, L i →
          #(ggpFinset a₀ ratio L) = ∏ i : Fin d, L i →
            c * (#(ggpFinset a₀ ratio L) : ℝ) ^ ((h : ℝ) - ε) ≤
              (#(h • ggpFinset a₀ ratio L) : ℝ) := by
    intro K _ _ _ d h _ hh ε hε
    have hh_gt1 : (h : ℝ) * (0 : ℝ) < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    obtain ⟨c, hc_pos, hc⟩ :=
      unconditional_bourgain_chang_few_products_many_sums.1 K h hh 0 ((2 : ℝ) ^ d) ε le_rfl
        hh_gt1 (by positivity) hε
    refine ⟨c, hc_pos, fun a₀ ratio L h0G hL_pos hproper => ?_⟩
    have hG_ne : (ggpFinset a₀ ratio L).Nonempty := Finset.card_pos.mp (hproper ▸ hL_pos)
    have hdb : (#(ggpFinset a₀ ratio L * ggpFinset a₀ ratio L) : ℝ) ≤
        (2 : ℝ) ^ d * (#(ggpFinset a₀ ratio L) : ℝ) ^ ((1 : ℝ) + 0) := by
      rw [add_zero, Real.rpow_one, hproper]
      have h1 := card_ggpFinset_mul_le a₀ ratio L
      exact_mod_cast h1
    exact hc (ggpFinset a₀ ratio L) hG_ne h0G (Or.inl hdb)
  refine ⟨hpart1, fun K _ _ _ h hh ε hε => ?_⟩
  obtain ⟨c, hc_pos, hc⟩ := hpart1 K 1 h le_rfl hh ε hε
  refine ⟨c, hc_pos, fun N a₀ r hN ha₀ hr hcard => ?_⟩
  have h1d_eq : ggpFinset a₀ (fun _ : Fin 1 => r) (fun _ : Fin 1 => N) =
      (Finset.range N).image fun i : ℕ => a₀ * r ^ i := by
    ext x
    simp only [ggpFinset, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range,
      Fin.prod_univ_one]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f 0, hf 0, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun _ => i, fun _ => hi, rfl⟩
  have h0G : (0 : K) ∉ (Finset.range N).image fun i : ℕ => a₀ * r ^ i := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i _ h0
    exact mul_ne_zero ha₀ (pow_ne_zero i hr) h0
  have hprod : ∏ _i : Fin 1, N = N := by simp
  have hres := hc a₀ (fun _ : Fin 1 => r) (fun _ : Fin 1 => N) (by rw [h1d_eq]; exact h0G)
    (by rw [hprod]; omega) (by rw [h1d_eq, hcard, hprod])
  rwa [h1d_eq, hcard] at hres

/-! ### 5. Theorem 7: Approximate Subring Dichotomy & Low-Multiplicity Representation Trade-off -/

private lemma sum_mem_nsmul {K : Type*} [AddCommMonoid K] [DecidableEq K]
    (A : Finset K) : ∀ (h : ℕ) (t : Fin h → K),
      t ∈ Fintype.piFinset (fun _ : Fin h => A) → (∑ i : Fin h, t i) ∈ h • A := by
  intro h
  induction h with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [Fin.sum_univ_succ, succ_nsmul']
    refine Finset.add_mem_add (Fintype.mem_piFinset.mp ht 0) ?_
    exact ih (fun i => t i.succ) (Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ht i.succ)

private lemma prod_mem_pow {K : Type*} [CommMonoid K] [DecidableEq K]
    (A : Finset K) : ∀ (h : ℕ) (t : Fin h → K),
      t ∈ Fintype.piFinset (fun _ : Fin h => A) → (∏ i : Fin h, t i) ∈ A ^ h := by
  intro h
  induction h with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [Fin.prod_univ_succ, pow_succ']
    refine Finset.mul_mem_mul (Fintype.mem_piFinset.mp ht 0) ?_
    exact ih (fun i => t i.succ) (Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ht i.succ)

private lemma sum_sumRepCount {K : Type*} [AddCommMonoid K] [DecidableEq K]
    (A : Finset K) (h : ℕ) : ∑ s ∈ h • A, sumRepCount A h s = (#A) ^ h := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := Fintype.piFinset fun _ : Fin h => A) (t := h • A)
    (f := fun t : Fin h → K => ∑ i : Fin h, t i) (sum_mem_nsmul A h)
  have hcard : #(Fintype.piFinset fun _ : Fin h => A) = (#A) ^ h := by
    simp [Fintype.card_piFinset]
  rw [hcard] at h1
  exact h1.symm

private lemma sum_prodRepCount {K : Type*} [CommMonoid K] [DecidableEq K]
    (A : Finset K) (h : ℕ) : ∑ p ∈ A ^ h, prodRepCount A h p = (#A) ^ h := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := Fintype.piFinset fun _ : Fin h => A) (t := A ^ h)
    (f := fun t : Fin h → K => ∏ i : Fin h, t i) (prod_mem_pow A h)
  have hcard : #(Fintype.piFinset fun _ : Fin h => A) = (#A) ^ h := by
    simp [Fintype.card_piFinset]
  rw [hcard] at h1
  exact h1.symm

private lemma markov_low_rep {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ) {c A_r h_r ε : ℝ}
    (hc : 0 < c) (hA : 0 < A_r)
    (hsum : (∑ x ∈ S, (r x : ℝ)) = A_r ^ h_r)
    (hS : 2 * c * A_r ^ (h_r - ε) ≤ (#S : ℝ)) :
    c * A_r ^ (h_r - ε) ≤ (#(S.filter fun x => (r x : ℝ) ≤ (1 / c) * A_r ^ ε) : ℝ) := by
  let Light := S.filter fun x => (r x : ℝ) ≤ (1 / c) * A_r ^ ε
  let Heavy := S.filter fun x => ¬ ((r x : ℝ) ≤ (1 / c) * A_r ^ ε)
  have hsplit : #S = #Light + #Heavy := by
    have hdisj : Disjoint Light Heavy := by
      rw [Finset.disjoint_left]
      intro x hxL hxH
      exact (Finset.mem_filter.mp hxH).2 (Finset.mem_filter.mp hxL).2
    have hunion : Light ∪ Heavy = S := by
      ext x
      simp only [Light, Heavy, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hHeavy_le : (#Heavy : ℝ) * ((1 / c) * A_r ^ ε) ≤ A_r ^ h_r := by
    calc (#Heavy : ℝ) * ((1 / c) * A_r ^ ε)
        = ∑ _x ∈ Heavy, ((1 / c) * A_r ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Heavy, (r x : ℝ) := Finset.sum_le_sum fun x hx =>
            le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ S, (r x : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ = A_r ^ h_r := hsum
  have hden_pos : 0 < (1 / c) * A_r ^ ε := mul_pos (by positivity) (Real.rpow_pos_of_pos hA ε)
  have hHeavy_ub : (#Heavy : ℝ) ≤ c * A_r ^ (h_r - ε) := by
    have h1 : (#Heavy : ℝ) ≤ A_r ^ h_r / ((1 / c) * A_r ^ ε) :=
      (le_div_iff₀ hden_pos).mpr hHeavy_le
    have h2 : A_r ^ h_r / ((1 / c) * A_r ^ ε) = c * A_r ^ (h_r - ε) := by
      rw [Real.rpow_sub hA]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hA ε).ne']
    rwa [h2] at h1
  have hsplit_r : (#S : ℝ) = (#Light : ℝ) + (#Heavy : ℝ) := by exact_mod_cast hsplit
  linarith

theorem unconditional_subring_obstruction_and_low_rep_count :
    SubringObstructionAndLowRepCountStmt := by
  constructor
  · intro K _ _ _ ε C hε hC
    obtain ⟨c₁, hc₁_pos, hc₁⟩ := erdos_szemeredi_nf K 2 (by omega) (ε / 2) (half_pos hε)
    obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
      (unconditional_four_way_sum_diff_prod_ratio K (ε / 2) (half_pos hε)).1
    let c₀ : ℝ := min c₁ c₂
    have hc₀_pos : 0 < c₀ := lt_min hc₁_pos hc₂_pos
    let R : ℝ := max 1 (C / c₀)
    have hR_ge1 : (1 : ℝ) ≤ R := le_max_left _ _
    let N₀ : ℕ := max 2 (Nat.ceil (R ^ (2 / ε)) + 1)
    refine ⟨N₀, fun A hAN => ?_⟩
    have hA_ge2 : 2 ≤ #A := (le_max_left 2 _).trans hAN
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
    have hA_gt_R : R ^ (2 / ε) < (#A : ℝ) := by
      have h1 : Nat.ceil (R ^ (2 / ε)) + 1 ≤ #A := (le_max_right 2 _).trans hAN
      have h2 : R ^ (2 / ε) ≤ (Nat.ceil (R ^ (2 / ε)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (R ^ (2 / ε)) : ℝ) + 1 ≤ (#A : ℝ) := by exact_mod_cast h1
      linarith
    have hC_lt : C * (#A : ℝ) ^ ((2 : ℝ) - ε) < c₀ * (#A : ℝ) ^ ((2 : ℝ) - ε / 2) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hA_gt_R (half_pos hε)
      rw [← Real.rpow_mul (by linarith), show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
        Real.rpow_one] at h1
      have h2 : C / c₀ < (#A : ℝ) ^ (ε / 2) := lt_of_le_of_lt (le_max_right _ _) h1
      have h3 : C < c₀ * (#A : ℝ) ^ (ε / 2) := by
        have := (div_lt_iff₀ hc₀_pos).mp h2; linarith
      have h4 := mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hA_pos ((2 : ℝ) - ε))
      have hmerge : (#A : ℝ) ^ (ε / 2) * (#A : ℝ) ^ ((2 : ℝ) - ε) = (#A : ℝ) ^ ((2 : ℝ) - ε / 2) := by
        rw [← Real.rpow_add hA_pos]; congr 1; ring
      rwa [mul_assoc, hmerge] at h4
    constructor
    · rintro ⟨hadd, hmul⟩
      have hmax := hc₁ A hA_ne
      simp only [two_nsmul, sq, Nat.cast_ofNat] at hmax
      have hmax_le : max (#(A + A) : ℝ) (#(A * A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε) :=
        max_le hadd hmul
      have hge : c₀ * (#A : ℝ) ^ ((2 : ℝ) - ε / 2) ≤ c₁ * (#A : ℝ) ^ ((2 : ℝ) - ε / 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hA_pos.le _)
      linarith
    · intro h0A
      rintro ⟨hsub, hdiv⟩
      have hmax := (hc₂ A hA_ne h0A).1
      have hmax_le : max (#(A - A) : ℝ) (#(A / A) : ℝ) ≤ C * (#A : ℝ) ^ ((2 : ℝ) - ε) :=
        max_le hsub hdiv
      have hge : c₀ * (#A : ℝ) ^ ((2 : ℝ) - ε / 2) ≤ c₂ * (#A : ℝ) ^ ((2 : ℝ) - ε / 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hA_pos.le _)
      linarith
  · intro K _ _ _ h hh ε hε
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := erdos_szemeredi_nf K h (by omega) ε hε
    let c : ℝ := c₀ / 2
    have hc_pos : 0 < c := half_pos hc₀_pos
    refine ⟨c, hc_pos, fun A hA => ?_⟩
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
    have hmax : 2 * c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h • A) : ℝ) (#(A ^ h) : ℝ) := by
      have h2c : 2 * c = c₀ := by dsimp only [c]; ring
      rw [h2c]
      exact hc₀ A hA
    rcases le_max_iff.mp hmax with hsum_ge | hprod_ge
    · left
      have hsum_eq : (∑ s ∈ h • A, (sumRepCount A h s : ℝ)) = (#A : ℝ) ^ (h : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast sum_sumRepCount A h
      exact markov_low_rep (h • A) (sumRepCount A h) hc_pos hA_pos hsum_eq hsum_ge
    · right
      have hprod_eq : (∑ p ∈ A ^ h, (prodRepCount A h p : ℝ)) = (#A : ℝ) ^ (h : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast sum_prodRepCount A h
      exact markov_low_rep (A ^ h) (prodRepCount A h) hc_pos hA_pos hprod_eq hprod_ge

end M19
