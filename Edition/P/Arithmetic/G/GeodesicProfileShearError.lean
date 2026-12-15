/- Reading edition
Shows that simultaneous shears increase the geodesic profile error by at most the number
of coefficients times their common weighted bound.
-/

import P.Arithmetic.F.FiniteShearInsertionIdentities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E

theorem geodesic_profile_map_shear (hVar3 : profileCoordinateShear) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → IntegerObservable) (z : σ → ℝ) (π ε : ℝ) (hs : SeparatedByPoints top bot) (hDataZ : JointLawApproximation Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    JointLawApproximation (map_mem2 (coordinateShear2 top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      JointLawApproximation (map_mem2 (coordinateShear2 top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [map_shear_eq_self_of_coeff_zero top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact hDataZ
    · intro b s hb ih
      rw [map_shear_insert_eq_row_comb top bot hs c Z hb, Finset.sum_insert hb]
      have h := hVar3 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [coeff_restrict_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem shear_profile_bound_of_input : coordinateShearRenamingReduction := by
  intro hBase A d n K hK σ _ _ B _ top bot c Z z hs hcard hDataZ hFibreData
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVar3, hVarTail⟩ := hBase.var
  have he : 0 < Real.exp (-K.hXAux) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.hXAux) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.hXAux) * Real.exp (-K.hXAux - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.hXAux - z (top β)) = Real.exp (-K.hXAux) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.hXAux) * Real.exp (-K.hXAux - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.hXAux - z (top β))) := by gcongr; exact hFibreData β
      _ = 2 * Real.exp (-K.hXAux) := by rw [e2]
  obtain ⟨g, hg⟩ := hVarTail Z _ z 0 _ hDataZ (geodesic_profile_map_shear hVar3 top bot c Z z 0 _ hs hDataZ hc)
  refine ⟨g, ?_⟩
  unfold IsAdapted at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have hHundredQLe : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.hundred_mul_q_pow_le_of_lt_real (by norm_num)
  rw [pow_one] at hHundredQLe
  have hp := hK.piBound2.2.1
  have hQ := hK.qpow_pos
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.hXAux)) ≤ K.Q * (2 * Real.exp (-K.hXAux)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hHundredQLe he.le]

end ArithmeticCore.E.InfiniteDepthScaling
