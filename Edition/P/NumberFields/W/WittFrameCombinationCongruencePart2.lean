/- Reading edition
Shows that entrywise congruence modulo pᵐ⁺¹ preserves frame combinations by transferring
congruence to primitive tagged rows.
-/

import P.NumberFields.O.OrbitFrameTransformationLawsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels

namespace FrameCombinationCongruence

variable {p : ℕ} [Fact p.Prime]

theorem taggedRow_apply {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (l : ℕ) :
    taggedWittRow r l = ∑ k, if positiveIndex A k = l then r k else 0 := by
  unfold taggedWittRow
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem taggedRow_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : taggedWittRow r 0 = 0 := by
  rw [taggedRow_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : positiveIndex A k ≠ 0 := by simp [positiveIndex]
  simp [this]

theorem taggedRow_tagNode {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (k : A) :
    taggedWittRow r (positiveIndex A k) = r k := by
  rw [taggedRow_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(positiveIndex A).injective.ne hb]
  · simp

theorem taggedRow_congrMod {A : Type} [Fintype A] (n : ℕ) (r r' : A → ResidueClosureWittVectors p)
    (h : ∀ k, (p : ResidueClosureWittVectors p) ^ n ∣ r k - r' k) : (taggedWittRow r).CompatibleOrder n (taggedWittRow r') := by
  intro l
  rw [taggedRow_apply, taggedRow_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem taggedRow_primitive_of_isFrame {A σ : Type} [Fintype A] {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  have hConstCoeffNeZero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hConstCoeffNeZero
  exact ⟨positiveIndex A l, by rw [taggedRow_tagNode]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end FrameCombinationCongruence

open FrameCombinationCongruence in
theorem frame_combination_congrMod : FrameCombinationCongruence := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLineSuccEq : ∀ α (j : Fin (m + 1)), R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1) =
      R.Λ.line (taggedWittRow (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (taggedRow_zero _) (taggedRow_zero _) (taggedRow_primitive_of_isFrame hw α) (by omega)
      (taggedRow_congrMod _ _ _ (hc α))
  unfold orbitFrameCombination
  simp only [hLineSuccEq]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
