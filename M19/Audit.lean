import M19.NumberFieldSumProduct

/-!
# Audit (`M19.Audit`)

Type-checks all seven theorem signatures against `M19.Statement` and verifies via
`#guard_msgs in #print axioms` that every theorem depends solely on the three standard
Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace M19.Audit

example : M19.BourgainChangFewProductsManySumsStmt :=
  M19.unconditional_bourgain_chang_few_products_many_sums
example : M19.FewSumsManyProductsStmt :=
  M19.unconditional_few_sums_many_products
example : M19.FourWaySumDiffProdRatioStmt :=
  M19.unconditional_four_way_sum_diff_prod_ratio
example : M19.ThreeSetAsymptoticSumProductStmt :=
  M19.unconditional_three_set_asymptotic_sum_product
example : M19.GAPMultiplicativeExpansionStmt :=
  M19.unconditional_gap_multiplicative_expansion
example : M19.GGPAdditiveExpansionStmt :=
  M19.unconditional_ggp_additive_expansion
example : M19.SubringObstructionAndLowRepCountStmt :=
  M19.unconditional_subring_obstruction_and_low_rep_count

/--
info: 'M19.unconditional_bourgain_chang_few_products_many_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M19.unconditional_bourgain_chang_few_products_many_sums

/-- info: 'M19.unconditional_few_sums_many_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M19.unconditional_few_sums_many_products

/--
info: 'M19.unconditional_four_way_sum_diff_prod_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M19.unconditional_four_way_sum_diff_prod_ratio

/--
info: 'M19.unconditional_three_set_asymptotic_sum_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M19.unconditional_three_set_asymptotic_sum_product

/--
info: 'M19.unconditional_gap_multiplicative_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M19.unconditional_gap_multiplicative_expansion

/-- info: 'M19.unconditional_ggp_additive_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M19.unconditional_ggp_additive_expansion

/--
info: 'M19.unconditional_subring_obstruction_and_low_rep_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms M19.unconditional_subring_obstruction_and_low_rep_count

end M19.Audit
