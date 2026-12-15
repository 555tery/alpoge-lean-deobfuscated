/- Reading edition
Collects monotonicity and positivity facts for the doubly exponential size function and a
self-power comparison, then assembles them into the tangent height step statement.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemDerivativeElimination)
open Fintype (card)

namespace ForwardStepReduction2

theorem size_mono5 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_pos2 (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem small_mono_size {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : Small2 X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : Small2 Y (size L') P :=
  ⟨hP.1.trans (size_mono5 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (size_mono5 hL)))⟩

theorem self_pow_le_self_pow {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end ForwardStepReduction2

open ForwardStepReduction2 in
theorem main_result_of_auxiliary_bounds : ForwardStepReduction2 := by
  intro hWeightStep hCut hWeightBound10 s τ _ _ a X L ℓ m J p ω U hsa hMulAux9 hEll4 hm hX hComponents hns
  simp only [AvoidsBoundedRelations, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, hHNonneg, hHBound2, hHSpec6⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', hHPrimeNonneg, hIndexWeightEq, hcoeff, hSubstSpec⟩ := hWeightStep (Fin s) U p H hHNonneg hsub
    refine Or.inl fun hno => hno H' hHPrimeNonneg ⟨hIndexWeightEq.trans hHBound2.1, fun b => ?_⟩ hSubstSpec
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact hHBound2.2 e
  · obtain ⟨ρ, hρ, het⟩ := hComponents
    obtain ⟨j, hj, H'', hIndexWeightEq, hnorm, hRegular6⟩ := hCut (Fin s) τ p U ρ ω H het hsub hHSpec6
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, hRegular6⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := hWeightBound10 (Fin s ⊕ U) a ℓ m X J H hcard hMulAux9 hm hX hHBound2
      refine ⟨hIndexWeightEq.trans (hHBound2.1.trans (size_mono5 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (self_pow_le_self_pow hHBound2.1 (size_pos2 ℓ))
    · rw [Function.update_of_ne hij]
      exact small_mono_size (hρ i) hXY hY hEll4

end ArithmeticCore.V.AtlasAssembly.SubstMap
