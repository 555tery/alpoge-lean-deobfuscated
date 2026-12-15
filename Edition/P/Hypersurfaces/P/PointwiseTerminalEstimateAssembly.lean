/- Reading edition
Combines common and individual pointwise inputs with left and right terminal conditions
and derivation identities to obtain the required estimate.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.A.AnalyticEvaluationOnLocalizedAlgebras
set_option autoImplicit false

namespace SmoothHypersurfaces2
open MvPolynomial ArithmeticCore ArithmeticCore.Hyperbolic2 Filter Topology

theorem estimate_of_pointwise_and_terminal : RootMonodromy → holomorphicMeanValueAndMontel → ExistsPeriodRepresentationWithDenominator → BranchDerivativeCompatibility → DerivationCriteria → AnalyticPeriodChartExistence := by
  intro sh holomorphic cast_val_of_dvd eval2_divX_decomp hDA2 k E ι _ _ _ _ _ p A _ τ δ ξ u normExponent fg hCutOut hδ ex hTransBasis
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (hDA2 k E).2.1 p ξ hTransBasis.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((hDA2 k E).2.2 E).2 p _ D' hCutOut d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((hDA2 k E).2.2 E).2 p ξ D hTransBasis hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, hDataZ, hS⟩ := cast_val_of_dvd k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) normExponent hTransBasis
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : ComplexVec p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have hIdem4 : ∀ q S, e q S = evalAt4 (complexifyPolynomial S) q := fun q S => LocalizedAnalyticEvaluation.hCoeffEq7 S q.1 q.2
  have flattenMatrix : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have productNorm : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.additional_joint_input_proof := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [hDataZ.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := LocalizedAnalyticEvaluation.compare_of_coordinate_dependence v (c := Polynomial.C Δ) (flattenMatrix ▸ (map_ne_zero_iff _ hTransBasis.1).2 fun z => Z.hDisc7 (by rw [hDataZ.1, z, map_zero]))
  rw [flattenMatrix] at hR pt
  have newPoint : ∀ q ∈ Z.periodPoints2, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, coordWeight⟩ := hDataZ.2.1
    refine pt (e q) (fun S z => ?_) (productNorm q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (coordWeight S).1 z
    rw [map_mul, hIdem4, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (newPoint q hq).nonempty
  choose! ev homogeneousEvaluation using newPoint
  have rightMulAction2 := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => rightMulAction2 (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.periodPoints2, ∀ (x : R) S, evalPolynomialAtParams ξ t S = aeval ξ Δ * x → ev q x = evalAt4 (complexifyPolynomial S) q / eval q.1 Z.additional_joint_input_proof := fun q hq x S a => by
    rw [homogeneousEvaluation q hq x 1 S (by rw [pow_one]; exact a), pow_one, productNorm, hIdem4]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * evalPolynomialAtParams ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, hDataZ, fun i => ⟨rightMulAction2 (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (homogeneousEvaluation q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, hIdem4])
  have analytic_at_aeval_tower : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have hCompat14 := ((holomorphic p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((productNorm (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((LocalizedAnalyticEvaluation.analytic_at_aeval_tower S hCompat14).div ((LocalizedAnalyticEvaluation.analytic_at_aeval_tower (Polynomial.C Δ) hCompat14).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (homogeneousEvaluation _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), rightMulAction2 (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), rightMulAction2 (.inr (.inr (.inr (i, j))))⟩
  refine ⟨analytic_at_aeval_tower, fun y => .of fun j i => ev (y, σ y) (V j i), LocalizedAnalyticEvaluation.continuous_on_matrix_of_entries fun j i => (analytic_at_aeval_tower (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact LocalizedAnalyticEvaluation.det_eval_ne_zero_of_left_inverse _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine LocalizedAnalyticEvaluation.shiftDerivation (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (restrictToVar j)
      (fun a => (analytic_at_aeval_tower (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => evalAt4 (complexifyPolynomial S) (z, σ z) / eval z Z.additional_joint_input_proof :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (LocalizedAnalyticEvaluation.coe_sum_mul_eq_sum_mul_swap _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (restrictToVar j)).trans ((eval2_divX_decomp k E p ξ t Δ Z (D j) j a S S' hDataZ (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end SmoothHypersurfaces2
