/- Reading edition
Proves that the chart transform of a nonzero polynomial whose coordinate weights are
bounded remains nonzero, using an embedding of coefficients as constant polynomials.
-/

module
public import P.Vojta.W.WittChartHomogenizationAndReduction

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

private lemma aeval_C_X_eq_C {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem witt_reduction_statement : WittReductionStatement := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : JetCoeffIndex K (m + 1) ι →ₐ[K] ChartPolynomial (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => zeroCoordIdx5 m (e.symm i)) (q.coeff b') *
        (∏ i, X (zeroCoordIdx5 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) *
        ∏ v ∈ b'.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => zeroCoordIdx5 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert aeval_C_X_eq_C (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (zeroCoordIdx5 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [zeroCoordIdx5]
    have h3 :
        Φ (∏ v ∈ b'.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [succCoordIdx]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (homogenizedWittLift p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b) := by
    unfold homogenizedWittLift
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ hIndexNe
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hIndexNe, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, coeff_zero_poly] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end ArithmeticCore.V.FourPointHypotheses
