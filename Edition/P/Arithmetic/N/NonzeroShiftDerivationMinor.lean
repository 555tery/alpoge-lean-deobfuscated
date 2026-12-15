/- Reading edition
Proves that on each chart some choice of coordinate ratios gives a nonsingular matrix of
shift derivation values.
-/

module
public import P.Arithmetic.D.DerivationsVanishOnChartRatios
public import P.Arithmetic.N.NonzeroMinorOfTrivialKernel

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
open StatementData

private theorem sum_smul_derivation_apply {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem exists_chart_minor_det_ne_zero (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.shiftDerivation j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine exists_det_ne_zero_of_ker_eq_bot (fun l j => P.shiftDerivation j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.shiftDerivation j = 0 := by
    refine derivation_eq_zero_of_kills_ratios P b _ fun l => ?_
    rw [sum_smul_derivation_apply (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.shiftDerivation.linearIndependent c hE j

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
