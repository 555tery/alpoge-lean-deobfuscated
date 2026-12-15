/- Reading edition
Combines invariance and homogeneity of lifted binary forms with a numerical degree
estimate to construct auxiliary Witt coordinate polynomials of prescribed weights.
-/

import P.ExplicitBounds.C.CurveWittCoordinateEmbeddings
import P.ExplicitBounds.T.TruncatedTaylorOperatorCongruences
import P.ExplicitBounds.W.WittTaylorOperatorHomogeneity
import P.ExplicitBounds.W.WeightedHomogeneousIdealExpansion

noncomputable section
namespace ArithBounds.Curves2
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem lift_renamed_binary_eq_rename (Δ : MvPolynomial (Fin 2) K) :
    renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem witt_derivation_lift_binary_eq_zero (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    correctedWittSDerivation p K (renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v hvMemVars => ?_
  rw [lift_renamed_binary_eq_rename] at hvMemVars
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvMemVars)
  fin_cases i <;> simp [witt_derivation_apply, pderiv_X]

private theorem lift_binary_weighted_homogeneous (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (curveWittWeights a p) δ := by
  classical
  rw [lift_renamed_binary_eq_rename]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • curveWittWeights a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [curveWittWeights, curveWeights]

end Helpers

private theorem auxiliary_weight_budget_le (p a M : ℕ) (ha : 1 ≤ a) :
    p * (witnessWeightBound a (M + 1) + 1) ≤
      (homogenizationWeight p a (M + 1) + ceilDivFourN p (M + 1)) *
        discriminantPower a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * ceilDivFourN p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [ceilDivFourN]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [witnessWeightBound, homogenizationWeight, discriminantPower, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem exists_weighted_witt_auxiliaries {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {w0 secondGenerator Q : CurveWittPolynomial K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : correctedWittSDerivation p K w0 ≠ 0) (hw1 : correctedWittSDerivation p K secondGenerator =
        -(w0 ^ (p - 1) * correctedWittSDerivation p K w0))
    (hWeightedHomogeneous : (correctedWittSDerivation p K w0).IsWeightedHomogeneous (curveWittWeights a p) (a * (N - 1)))
    (hLocalBound3 : w0.IsWeightedHomogeneous (curveWittWeights a p) (a * N))
    (hLocalSpec : secondGenerator.IsWeightedHomogeneous (curveWittWeights a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (curveWittWeights a p) (homogenizationWeight p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (homogenizationWeight p a N + ceilDivFourN p N), w0,
        secondGenerator}) :
    ∃ P A powerCoeff generatorCoeff : CurveWittPolynomial K, P.IsWeightedHomogeneous (curveWittWeights a p) (p
      * witnessWeightBound a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w0 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (correctedWittSDerivation p K w0) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ discriminantPower a N) ∧
      renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * discriminantPower a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (witnessWeightBound a N + 1)) + powerCoeff * w0 ^ p + generatorCoeff * secondGenerator ∧
      A.IsWeightedHomogeneous (curveWittWeights a p)
        (p * (discriminantPower a N * δ + witnessWeightBound a N) - p * (witnessWeightBound a N + 1)) ∧
      powerCoeff.IsWeightedHomogeneous (curveWittWeights a p)
        (p * (discriminantPower a N * δ + witnessWeightBound a N) - p * (a * N)) ∧
      generatorCoeff.IsWeightedHomogeneous (curveWittWeights a p)
        (p * (discriminantPower a N * δ + witnessWeightBound a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : correctedWittSDerivation p K (renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * discriminantPower a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, witt_derivation_lift_binary_eq_zero, smul_zero, smul_zero]
  have hX : ∀ k, correctedWittSDerivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, witt_derivation_apply, pderiv_X]
  have hEvalIdentity : (scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0
      (Q ^ discriminantPower a (M + 1))).IsWeightedHomogeneous (curveWittWeights a p)
        (p * witnessWeightBound a (M + 1)) := by
    have hWeightedHomog : w0.IsWeightedHomogeneous (fun v => (curveWittWeights a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (isWeightedHomogeneous_intCast_weights_iff _ _ _).2 hLocalBound3 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := truncated_taylor_weighted_homogeneous hp a ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2 hWeightedHomogeneous)
      hWeightedHomog ((isWeightedHomogeneous_intCast_weights_iff _ _ _).2 (hQ.pow (discriminantPower a (M + 1))))
    rw [← isWeightedHomogeneous_intCast_weights_iff]
    convert h using 1
    simp only [witnessWeightBound, homogenizationWeight, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have hVanishImplies : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w0 = 0 →
      eval ξ (scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (Q ^ discriminantPower a (M + 1))) =
        eval ξ (correctedWittSDerivation p K w0) ^ (2 * p) * eval ξ Q ^ discriminantPower a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (truncated_taylor_sub_mem_span (correctedWittSDerivation p K) p (correctedWittSDerivation p K w0) w0
          (Q ^ discriminantPower a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMemEq⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ discriminantPower a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (homogenizationWeight p a (M + 1) +
        ceilDivFourN p (M + 1))) ^ discriminantPower a (M + 1) ∈ Ideal.span {w0, secondGenerator} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [hMemEq, add_sub_cancel_left])
  obtain ⟨powerCoeff, generatorCoeff, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have hPowProduct : renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * discriminantPower a (M + 1)) *
      scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (Q ^ discriminantPower a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((homogenizationWeight p a (M + 1) +
        ceilDivFourN p (M + 1)) * discriminantPower a (M + 1)) *
          scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (α ^ discriminantPower a (M + 1)) +
        (scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (w0 * powerCoeff) +
          scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (secondGenerator * generatorCoeff)) := by
    rw [← truncated_taylor_const_mul _ _ _ _ hL, ← truncated_taylor_const_mul _ _ _ _ (hX _),
      ← truncated_taylor_add, ← truncated_taylor_add]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (witnessWeightBound a (M + 1) + 1)), w0 ^ p, secondGenerator])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (witnessWeightBound a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {w0 ^ p, secondGenerator} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have hPowProduct2 : renameToZerothCoordinates2 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * discriminantPower a (M + 1)) *
      scaledTaylorSum p (correctedWittSDerivation p K) (correctedWittSDerivation p K w0) w0 (Q ^ discriminantPower a (M + 1)) ∈ I := by
    rw [hPowProduct]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (auxiliary_weight_budget_le p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (truncated_taylor_base_mul_mem_pow _ p _ w0 powerCoeff rfl))
    · exact truncated_taylor_aux_mul_mem_span _ p _ w0 secondGenerator generatorCoeff hw1
  have hComponentPow : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (witnessWeightBound a (M + 1) + 1)),
      w0 ^ p, secondGenerator] i).IsWeightedHomogeneous (curveWittWeights a p)
        (![p * (witnessWeightBound a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [curveWittWeights, curveWeights] using
        (isWeightedHomogeneous_X K (curveWittWeights a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (witnessWeightBound a (M + 1) + 1))
    · simpa using hLocalBound3.pow p
    · exact hLocalSpec
  have hLP := ((lift_binary_weighted_homogeneous a p hΔ).pow
    (p * discriminantPower a (M + 1))).mul hEvalIdentity
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, hcSpec⟩ := exists_weighted_homogeneous_coeffs _ _ _ hComponentPow hLP hPowProduct2
  refine ⟨_, c 0, c 1, c 2, hEvalIdentity, hVanishImplies, ?_, (hcSpec 0).1, (hcSpec 1).1, (hcSpec 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ArithBounds.Curves2
