/- Reading edition
Shows that exchanging approximately equal components of independent pairs preserves
approximate joint laws and establishes a renaming principle for equivariant models.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.PrimeCoordinates.L.LocalRenamingsAndDisjointSupports
import P.PrimeCoordinates.U.UniformCoordinatesAndIndependentLaws
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.G.GeodesicConvexityAndRigidity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace
open AuxiliaryTheory.PrimeCoordinates (pair2 ApproxEqualJointLaws)

namespace EquivariantRenamingTransfer
variable {Γ : Type}
theorem approx_joint_laws_swap_of_indep {E₁ E₂ E₃ E₄ : SampleDomain → Γ} (h : Indep (pair2 E₄ E₃) (pair2 E₂ E₁)) (hIndep63 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : ApproxEqualJointLaws E₃ E₁) : ApproxEqualJointLaws (pair2 (pair2 E₄ E₃) (pair2 E₂ E₁)) (pair2 (pair2 E₄ E₁) (pair2 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, prob (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      prob (fun ω => E₄ ω = a) * prob (fun ω => E₁ ω = b) * (prob (fun ω => E₂ ω = c) * prob fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, hIndep63.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (PrimeCoordinates.Locality.prob_congr fun ω => by tauto)))
  ring

theorem rename_inv_rename (g : finiteRenamingGroup) (E : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end EquivariantRenamingTransfer
open EquivariantRenamingTransfer

theorem equivariant_renaming_transfer : EquivariantRenamingReduction := by
  intro K _ W Γ E x δ loc fix hIndepBound
  have hSmulEqOfRenameEq : ∀ a b : finiteRenamingGroup, rename2 a E = rename2 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (rename2 b⁻¹) e).trans (rename_inv_rename b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have hDistLeOfIndep : ∀ a b : finiteRenamingGroup, Indep (rename2 a E) (rename2 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.rename2 b⁻¹
    rw [rename_inv_rename] at h'
    have := hIndepBound (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := PrimeCoordinates.Locality.exists_common_dependence loc (loc.rename2 h)
    obtain ⟨g, I', hRenamedUnion, hRenamedIndep⟩ := PrimeCoordinates.exists_involutive_swap_disjoint I ∅
    rw [Finset.union_empty] at hRenamedUnion
    have hg := hRenamedIndep.depends_on_rename (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := hIndepBound g (PrimeCoordinates.indep_of_disjoint_supports hg hE hRenamedUnion)
    have d₂ := hDistLeOfIndep g h (PrimeCoordinates.indep_of_disjoint_supports hg hh hRenamedUnion)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pair2 (rename2 (g' * g) E) (rename2 g' E)) (pair2 (rename2 g E) E) := h
    have hDistSmulLe : dist x (g' • x) ≤ δ :=
      hIndepBound g' (h'.mono (PrimeCoordinates.Locality.snd_factors_through_pair _ _) (PrimeCoordinates.Locality.snd_factors_through_pair _ _))
    have hDistMulSmulLe : dist (g • x) ((g' * g) • x) ≤ δ :=
      hDistLeOfIndep _ g (h'.mono (PrimeCoordinates.Locality.fst_factors_through_pair _ _) (PrimeCoordinates.Locality.fst_factors_through_pair _ _))
    obtain ⟨γ, hγ⟩ := PrimeCoordinates.conj' (h'.1.pair2 h'.2.1) (((loc.rename2 (g' * g)).pair2 loc).pair2 ((loc.rename2 g).pair2 (loc.rename2 g')))
      (approx_joint_laws_swap_of_indep h' (h₂₁.rename2 g') h₂₁ (PrimeCoordinates.Locality.same_law_of_action loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := hSmulEqOfRenameEq _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : finiteRenamingGroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.actOn_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_box_eq_of_compatible _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_box_eq_of_compatible _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistSmulLe
    have q := normalize_to_quadric (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end ArithmeticCore.NumberFields.SlopeEstimates
