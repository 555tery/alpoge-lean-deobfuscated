/- Reading edition
Proves a specialized product rule and linear independence of evaluated coordinate
derivatives, then characterizes simultaneous weight nonvanishing by the local monomial
value.
-/

import P.Hyperbolicity.N.NormalizedLogGeneratorCoordinates
import P.Hyperbolicity.M.MatrixFactorRankAndFrameIndependence

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : ImportedModel k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)} (ψ : localSubring2 Y b q →+* ℂ)
  {derivs3 : Fin n → Derivation k K K} {z : Fin n → K}

theorem specialized_derivation_sum_mul (hDerivMem15 : ∀ m, ∀ w ∈ Y.localRing2 b q, derivs3 m w ∈ Y.localRing2 b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    ∑ m, c m * localEval2 ψ (derivs3 m (u * w)) =
      localEval2 ψ u * ∑ m, c m * localEval2 ψ (derivs3 m w) +
        localEval2 ψ w * ∑ m, c m * localEval2 ψ (derivs3 m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    local_eval_add ψ (mul_mem_local_ring hu (hDerivMem15 m w hw)) (mul_mem_local_ring hw (hDerivMem15 m u hu)),
    local_eval_mul ψ hu (hDerivMem15 m w hw), local_eval_mul ψ hw (hDerivMem15 m u hu)]
  ring

theorem specialized_ratio_derivs_independent
    (hunit : ∀ t : Y.chart2 b, t ∉ q.asIdeal → localEval2 ψ t ≠ 0)
    (hDz : ∀ m i, derivs3 m (z i) = if i = m then 1 else 0)
    (hDerivMem15 : ∀ m, ∀ w ∈ Y.localRing2 b q, derivs3 m w ∈ Y.localRing2 b q)
    (hz : ∀ i, z i ∈ Y.localRing2 b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      localEval2 ψ (derivs3 m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * localEval2 ψ (derivs3 m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have hRecover : ∀ w ∈ Y.chart2 b, ∑ m, c m * localEval2 ψ (derivs3 m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, local_eval_zero]
    | add u w hu hw hInductionStep ihw =>
      have hu' := mem_localRing_of_mem_chart Y b q hu
      have hw' := mem_localRing_of_mem_chart Y b q hw
      simp only [map_add, local_eval_add ψ (hDerivMem15 _ u hu') (hDerivMem15 _ w hw'), mul_add,
        Finset.sum_add_distrib, hInductionStep, ihw, add_zero]
    | mul u w hu hw hInductionStep ihw =>
      rw [specialized_derivation_sum_mul ψ hDerivMem15 c (mem_localRing_of_mem_chart Y b q hu)
        (mem_localRing_of_mem_chart Y b q hw), hInductionStep, ihw, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.localRing2 b q, ∑ m, c m * localEval2 ψ (derivs3 m w) = 0 := by
    intro w hw
    obtain ⟨t, hCeilLtSize, hSlotAdd⟩ := id hw
    have h1 := hRecover _ hSlotAdd
    have h2 := hRecover _ t.2
    rw [specialized_derivation_sum_mul ψ hDerivMem15 c (mem_localRing_of_mem_chart Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t hCeilLtSize)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (localEval2 ψ), local_eval_one, local_eval_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem weights_ne_zero_iff_monomial_ne_zero {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.localRing2 b q) :
    (∀ m, localEval2 ψ (baseOrOne z a m) ≠ 0) ↔ localEval2 ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [local_eval_prod ψ _ fun i _ => pow_mem_local_ring (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [local_eval_pow ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, baseOrOne]
  by_cases h : a m = 0
  · simp [h, local_eval_one]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
