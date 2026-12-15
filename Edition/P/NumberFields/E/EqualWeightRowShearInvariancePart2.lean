/- Reading edition
Builds simultaneous row additions by inserting one pair at a time and proves that equal
weights on paired rows yield a constant filtration witness.
-/

import P.NumberFields.R.RowGramBoundByPairSupportReductionPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace SaturationOfEqualPairedWeights

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_addScaledRows {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : ResidueClosureWittVectors p) {M :
        Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) :
    IsFrame2 (inverseBasisMatrix top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame2 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeCoordinates.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverseBasisMatrix, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def addScaledRowsOn {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : ResidueClosureWittVectors p) (w :
    Matrix σ A (ResidueClosureWittVectors p))
    (S : Finset B) : Matrix σ A (ResidueClosureWittVectors p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem addScaledRowsOn_eq_subtype {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p))
    (S : Finset B) : addScaledRowsOn top bot t w S = inverseBasisMatrix (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [addScaledRowsOn, inverseBasisMatrix]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem isFrame_addScaledRowsOn {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : ResidueClosureWittVectors p) {w :
        Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w)
    (S : Finset B) : IsFrame2 (addScaledRowsOn top bot t w S) := by
  rw [addScaledRowsOn_eq_subtype]
  refine isFrame_addScaledRows ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem addScaledRowsOn_insert {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : ResidueClosureWittVectors p) (w :
        Matrix σ A (ResidueClosureWittVectors p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : addScaledRowsOn top bot t w (insert β S) =
      (addScaledRowsOn top bot t w S).updateRow (top β)
        (addScaledRowsOn top bot t w S (top β) + ((p : ResidueClosureWittVectors p) ^ 0 * t) •
            addScaledRowsOn top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [addScaledRowsOn, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem add_scaled_rows_eq_of_equal_weights [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n}
    {κ : ℝ} {ζ : PrimePowerCombination W n} (hR : WittFrameCombinationLaws ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
        (top bot : B → σ) (t : ResidueClosureWittVectors p)
    (b : σ × Fin n → ℝ≥0) (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (inverseBasisMatrix top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (addScaledRowsOn top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [addScaledRowsOn]
    | insert β S hβ ih =>
      have hTopNeBot : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [addScaledRowsOn_insert hinj t w hβ, hR.shearMatrix Z _ b (top β) (bot β) 0 t hTopNeBot hDataZ
          (isFrame_addScaledRowsOn hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : inverseBasisMatrix top bot t w = addScaledRowsOn top bot t w Finset.univ := by
    ext α l
    simp only [inverseBasisMatrix, addScaledRowsOn]
  rw [hu]
  exact key _

end SaturationOfEqualPairedWeights

theorem saturation_of_equal_paired_weights : SaturationOfEqualPairedWeights := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hDataZ hw hinj hb
  have hXiInv : ∀ t, ξ Z (inverseBasisMatrix top bot t w) b = ξ Z w b := fun t =>
    SaturationOfEqualPairedWeights.add_scaled_rows_eq_of_equal_weights hR Z w top bot t b hDataZ hw hinj hb
  have hm : pairedMassDifference κ top bot b = 0 := by
    unfold pairedMassDifference
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨PrimeCoordinates.AbcCriteria.constant_lift_has_finite_degree _, ?_, ?_, ?_⟩
  · rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, hXiInv]
  · exact Eventually.of_forall fun t => by rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, hXiInv]
  · simp only [hXiInv, hm, LocalModels.ProjectiveFiltration.extension_basic, LocalModels.ProjectiveFiltration.degree4,
      LocalModels.ProjectiveFiltration.extendedDegree_constantLift, ENNReal.toReal_zero, sub_zero, le_refl]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
