/- Reading edition
Combines torsion and pole estimates into radical bounds, specializes arithmetic
inequalities at explicit parameters and converts exceptional height bounds into polynomial
and cardinality bounds.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData

theorem stable_cyclic_radical_of_product {B C : ℕ} (hr : StableCyclicTorsionProductDescends) (ho : GeometricTorsionValuationBounds)
    (he : EmbeddedTorsionProductLowerBound2 B) (hc : TorsionProductRadicalBound B C) : StableCyclicRadicalBound C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem torsion_field_radical_of_pole_orders {C : ℕ} (ho : TorsionFieldPoleOrderAlternative) (hc : PoleOrderRadicalBound C) :
    PrimeToPTorsionFieldRadicalBound C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem joint_estimate_of_number_field_abc (hs : UniformAbcImpliesJointEstimate) (hl : LocalRadicalOrderBound)
    (hz : GlobalInvariantHeightComparisons) (hj : ExceptionalJDiscriminantBound) {A : ℕ → ℕ →
        ℕ} (hA : HeightConductorBoundFamily A) (d : ℕ) :
    UniformJointHeightEstimate d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem one_le_natural_abc_constant {K : ℕ → ℕ} (hK : NaturalAbcBound K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem invariant_power_of_natural_abc (hi : AbcBoundImpliesGcdScaledBound) (hh : GcdScaledAbcImpliesRadicalPowerBound)
    (hm : MinimalModelCommonScaleBound) (hg : RadicalPowerImpliesInvariantPower) {K : ℕ → ℕ} (hK : NaturalAbcBound K) :
    ExplicitInvariantPowerBound (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast one_le_natural_abc_constant hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem exceptional_polynomial_of_height (he : BoundedPolynomialFromHeight) {H : ℕ → ℕ → ℕ}
    (hH : UniformJHeightBound2 H) :
    ExceptionalJPolynomialBound fun d g => exponentialCoefficientBound d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem exceptional_count_of_polynomial (hc : BoundedPolynomialRootCount) {c : ℕ → ℕ → ℕ}
    (he : ExceptionalJPolynomialBound c) : ExceptionalJCardinalityBound fun d g => coefficientCountBound d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end ArithmeticResults.EllipticArithmetic
