/- Reading edition
Uses weighted span laws to place products of powers of zeroth Witt coefficients in
filtration level (N + θ)c and derives the rescaled coefficient decomposition estimate.
-/

import P.Arithmetic.C.ClearedWittPerturbationCoefficientsPart2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

lemma PrimePowerBounds.zero_coeff_power_product_mem_span (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : WittWeightBound p K (m + 1) w c u) (hu₁ : WittWeightBound p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      evalSpace p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := hSLLe p K (m + 1) η S w
  have hFiltration2 := PrimePowerBounds.pow_mem_evaluatedFiltration3 hSLLe (m + 1) w (PrimePowerBounds.coeff_zero_pow_mem_evaluated_filtration hSLLe m c w hu) N
  have hSmall9 : (δ : S) ∈ evalSpace p K (m + 1) w 0 := by
    have := PrimePowerBounds.intCast_mem_evaluatedFiltration_zero hSLLe (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ hSmall9 (PrimePowerBounds.coeff_zero_pow_mem_evaluated_filtration hSLLe m c w hu₁)
  have hrj := PrimePowerBounds.pow_mem_evaluatedFiltration3 hSLLe (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at hFiltration2
  refine hmono ?_ (hmul _ _ _ _ hFiltration2 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem zero_coeff_span_estimate : RescaledCoeffDecompositionReduction := by
  intro hSLLe hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hLevelSet hu1 hLow4
    J hIndexJ
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hU7, hUx, -⟩ := hLevelSet
  obtain ⟨R, hRBound2, hR⟩ := hT
  have hDeltaCases : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : WittWeightBound p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', hRoot9⟩ := hU7
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (hSLLe p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set TowerZeroBound := rescaledWittJet p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with hFEq5
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hFEq5]
    simp [Polynomial.eval_finset_sum, PrimePowerBounds.sum_zero_pow_eq_one (Nat.succ_pos B)]
  have key := PrimePowerBounds.cleared_perturbation_quotient_eq (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ hDeltaCases
  have hCoeffBound := PrimePowerBounds.coeff_zero_of_index_lt_bound (Ideal.Quotient.eq.mp key) hIndexJ
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at hCoeffBound
  have hL := PrimePowerBounds.scaled_eval_mul_coeff_bound hSLLe (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF TowerZeroBound J hIndexJ hLow4
    (PrimePowerBounds.zero_coeff_power_product_mem_span hSLLe w u u₁ hU7.1 hu₁ hDeltaCases)
  have hW := PrimePowerBounds.cleared_evaluation_coeff_bound (b := B) (D := D) (θ := θ) hDeltaCases R hRBound2 u u' t y J
    (lt_of_le_of_lt (PrimePowerBounds.pPowWeight_le_index hΓ J) hIndexJ)
  rw [hCoeffBound] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * TowerZeroBound.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (PrimePowerBounds.clearedEvaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (PrimePowerBounds.clearedEvaluation p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * TowerZeroBound.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((hSLLe p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end ArithmeticCore.FixedDegree2
