/- Reading edition
Combines the auxiliary polynomial existence, chart weight bound, nonvanishing, and ideal
membership statements to conclude the main chart vanishing result for Witt regular
systems.
-/

module
public import P.Vojta.W.WittChartHomogenizationAndReduction

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.Approximation3
open Fintype (card)

theorem auxiliary_counting_reduction : auxiliaryCountingReduction := by
  intro hU hSlotAdd hPowNeZero hEvalZero hForms hch hCount hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (reindexPolynomials e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindexPolynomials
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, hEtaAux, hEtaSpec⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (reindexPolynomials e ρ) hf
  obtain ⟨q, hq, hc, ht, hw, hQAux, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hCount η hEtaAux hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨homogenizedWittLift p K e (2 ^ l) (l + 10 * g + 10) q, hPowNeZero p K _ _ e _ _ q ht' hq,
    hSlotAdd p K _ _ e _ _ q hc ht', hEvalZero p K σ ν ρ l y _ _ e η hEtaSpec q ht' hw hk, ?_⟩
  exact hForms p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hQAux

end ArithmeticCore.V.FourPointHypotheses
