/- Reading edition
Bounds elimination polynomial norms, transfers polynomial congruences to adic estimates,
and controls coefficients, degrees and variables of sums indexed by bounded exponent
vectors.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.T.TaylorTailAndEliminationAdicEstimates
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates
import P.AdditionalResults.T.TaylorTailEliminationNormBounds
import P.AdditionalResults.S.ShearCoordinateChangeLemmas
import P.AdditionalResults.K.KernelTestShearAndParameterBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.KernelTestConstruction

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

theorem bound_succ_le_pow (δ : ℕ) (hδ : 1024 ≤ δ) : eliminationOrder δ + 1 ≤ δ ^ 15 := by
  have h1 : 11 ^ 10 ≤ δ ^ 4 := (show 11 ^ 10 ≤ 1024 ^ 4 by norm_num).trans (Nat.pow_le_pow_left hδ 4)
  have : eliminationOrder δ ≤ δ ^ 14 := by
    unfold eliminationOrder rho2
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h1
      _ = δ ^ 14 := by rw [← pow_add]
  have h3 : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
  calc eliminationOrder δ + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
    _ ≤ δ ^ 15 := add_powers_le_higher_power (by omega) (by      norm_num) (by norm_num)

theorem input_coeff_norm_le_two_pow_delta314 (δ : ℕ) (hδ : 1024 ≤ δ) (N : Polynomial TenVarPoly) (hNatDegreeLe3 : N.natDegree ≤ eliminationOrder δ)
    (hCoeffNormLe2 : ∀ i, mvPolynomialCoeffNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    dominanceTransferBound N ≤ 2 ^ δ ^ 314 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  rw [coeff_norm_sum_eq_of_support_subset N _ Polynomial.supp_subset_range_natDegree_succ]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hCoeffNormLe2 i).trans ?_
  rw [Finset.card_range, smul_eq_mul]
  have hB : 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ δ ^ 313 := by
    have : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
      exact (Nat.add_le_add_left this _).trans (add_powers_le_higher_power h2 (by norm_num) (by norm_num))
    exact mul_le_two_pow_pow h2 le_rfl (pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow this) le_rfl le_rfl) (by norm_num) (by norm_num)
  exact mul_le_two_pow_pow h2 (le_two_pow_of_le_delta_pow ((Nat.succ_le_succ hNatDegreeLe3).trans (bound_succ_le_pow δ hδ))) hB (by norm_num) (by norm_num)

theorem add_bound_le_pow (δ T' : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) : T' + finalDegreeBound δ ≤ δ ^ 674 :=
  (Nat.add_le_add_right hT' _).trans (add_powers_le_higher_power (by omega) (by norm_num) (by norm_num))

theorem elimination_norm_le_two_pow_delta1533 (δ T' c : ℕ) (hδ : 1024 ≤ δ) (hT' : T' ≤ δ ^ 673) (hc : c ≤ 3 * δ ^ 24)
    (lam : Fin 10 → TenVarPoly) (hLamNorm : ∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ (δ ^ 2)) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly)
    (hNatDegreeLe3 : N.natDegree ≤ eliminationOrder δ)
    (hCoeffNormLe2 : ∀ i, mvPolynomialCoeffNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14))
    (hk : weightAt.natDegree ≤ δ ^ 43)
    (hCoeffSumLe : ∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n) ≤ 2 ^ (δ ^ 892))
    (hNormPos8 : mvPolynomialCoeffNorm α ≤ 2 ^ (δ ^ 1530)) (hBetaNormLe : mvPolynomialCoeffNorm β' ≤ 2 ^ (δ ^ 1530)) :
    dominanceTransferBound (combinedEliminationPolynomial lam (finalDegreeBound δ) T' c N weightAt α β') ≤ 2 ^ δ ^ 1533 := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set T := T' + finalDegreeBound δ with hTDef
  have hT := add_bound_le_pow δ T' hδ hT'
  have hOneLeT : 1 ≤ T := by
    have : 1 ≤ finalDegreeBound δ := Nat.one_le_pow _ _ (by omega)
    omega
  have hPowSucc : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  set P := dominanceTransferBound (scaledTaylorTail (finalDegreeBound δ) T c) * (2 ^ (δ ^ 2)) ^ (2 * T) + 1 with hP
  have hTBound := (shifted_mapped_tail_norm_le lam _ hM hLamNorm (finalDegreeBound δ) T c).trans (Nat.le_succ _)
  refine (elimination_coeff_norm_le lam (finalDegreeBound δ) T' c N weightAt α β' P (by omega) hTBound).trans ?_
  have hFactorialLe : T.factorial ≤ 2 ^ δ ^ 1348 := factorial_le_two_pow_delta_pow h1 hT
  have hμf : (finalDegreeBound δ).factorial ≤ 2 ^ δ ^ 56 := factorial_le_two_pow_delta_pow h1 (le_of_eq rfl)
  have hc3 : (c + 1) ^ 3 ≤ 2 ^ δ ^ 26 := by
    have : c + 1 ≤ δ ^ 25 := by
      have : 3 * δ ^ 24 + 1 ≤ δ * δ ^ 24 := by
        have := Nat.one_le_pow 24 δ (by omega); nlinarith
      have e : δ ^ 25 = δ * δ ^ 24 := by rw [← pow_succ']
      omega
    exact pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow this) (show 3 ≤ δ ^ 1 by rw [pow_one]; omega) le_rfl
  have hPowLe : (100 * T) ^ T ≤ 2 ^ δ ^ 1349 := by
    have : 100 * T ≤ δ ^ 675 := by rw [← hPowSucc]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_two_pow_delta_pow h1 (le_two_pow_of_le_delta_pow this) hT (by norm_num)
  have hLinearLe : 3 * T + 1 ≤ 2 ^ δ ^ 675 := by
    refine le_two_pow_of_le_delta_pow ?_
    rw [← hPowSucc]; nlinarith
  have hExpPowLe : (2 ^ (δ ^ 2)) ^ (2 * T) ≤ 2 ^ δ ^ 677 := by
    have : 2 * T ≤ δ ^ 675 := by rw [← hPowSucc]; exact Nat.mul_le_mul (by omega) hT
    exact pow_le_two_pow_delta_pow h1 (le_refl _) this (by norm_num)
  have hb1 : (c + 1) ^ 3 * (finalDegreeBound δ).factorial ≤ 2 ^ δ ^ 57 := mul_le_two_pow_pow h2 hc3 hμf (by norm_num) (by norm_num)
  have hb2 : (c + 1) ^ 3 * (finalDegreeBound δ).factorial * T.factorial ≤ 2 ^ δ ^ 1349 :=
    mul_le_two_pow_pow h2 hb1 hFactorialLe (by norm_num) (by norm_num)
  have hProductBound : (c + 1) ^ 3 * (finalDegreeBound δ).factorial * T.factorial * (100 * T) ^ T ≤ 2 ^ δ ^ 1350 :=
    mul_le_two_pow_pow h2 hb2 hPowLe (by norm_num) (by norm_num)
  have hb : dominanceTransferBound (scaledTaylorTail (finalDegreeBound δ) T c) ≤ 2 ^ δ ^ 1351 := (scaled_tail_coeff_norm_le _ _ _).trans
    (mul_le_two_pow_pow h2 hLinearLe hProductBound (by norm_num) (by norm_num))
  have hPb : P ≤ 2 ^ δ ^ 1353 :=
    flow_comp_of_combined_direction h2 (mul_le_two_pow_pow (e := 1352) h2 hb hExpPowLe (by norm_num) (by norm_num)) (show 1 ≤ 2 ^ δ ^ 0 by simp) (by norm_num) (by norm_num)
  have hPPowBound : P ^ weightAt.natDegree ≤ 2 ^ δ ^ 1396 := pow_le_two_pow_delta_pow h1 hPb hk (by norm_num)
  have hFactPowBound : T.factorial ^ weightAt.natDegree ≤ 2 ^ δ ^ 1391 := pow_le_two_pow_delta_pow h1 hFactorialLe hk (by norm_num)
  have hN := input_coeff_norm_le_two_pow_delta314 δ hδ N hNatDegreeLe3 hCoeffNormLe2
  have f1 : T.factorial ^ weightAt.natDegree * mvPolynomialCoeffNorm α ≤ 2 ^ δ ^ 1531 := mul_le_two_pow_pow h2 hFactPowBound hNormPos8 (by norm_num) (by norm_num)
  have f2 : T.factorial ^ weightAt.natDegree * mvPolynomialCoeffNorm α * dominanceTransferBound N ≤ 2 ^ δ ^ 1532 :=
    mul_le_two_pow_pow h2 f1 hN (by norm_num) (by norm_num)
  have g1 : (∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n)) * T.factorial ^ weightAt.natDegree ≤
      2 ^ δ ^ 1392 := mul_le_two_pow_pow h2 hCoeffSumLe hFactPowBound (by norm_num) (by norm_num)
  have g2 : (∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n)) * T.factorial ^ weightAt.natDegree *
      P ^ weightAt.natDegree ≤ 2 ^ δ ^ 1397 := mul_le_two_pow_pow h2 g1 hPPowBound (by norm_num) (by norm_num)
  have hFinalBound := mul_le_two_pow_pow h2 hBetaNormLe g2 (show 1530 < 1531 by norm_num) (by norm_num)
  exact flow_comp_of_combined_direction h2 f2 hFinalBound (by norm_num) (by norm_num)

theorem adic_bound_of_relation_congruence {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
    (coords5 : Fin 10 → F) (hCoordsIntegral2 : ∀ i, Core.adicAbs2 p (coords5 i) ≤ 1) (t : F) (ht : Core.adicAbs2 p t ≤ 1) (T' : ℕ)
    (auxPoly2 : TenVarPoly) (Rel A : Fin 10 → Polynomial TenVarPoly) (s : Finset (Fin 10))
    (hcong : ∀ i < T', (Polynomial.C auxPoly2 - ∑ j ∈ s, A j * Rel j).coeff i = 0)
    (hrel : ∀ j ∈ s, Core.adicAbs2 p (((Rel j).map (ev coords5)).eval t) ≤ Core.adicAbs2 p t ^ T') :
    Core.adicAbs2 p (aeval coords5 auxPoly2) ≤ Core.adicAbs2 p t ^ T' := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.2 hcong
  have h := congrArg (fun P => (P.map (ev coords5)).eval t) hQ
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : aeval coords5 auxPoly2 = ∑ j ∈ s, ((A j).map (ev coords5)).eval t * ((Rel j).map (ev coords5)).eval t +
      t ^ T' * (Q.map (ev coords5)).eval t := by
    rw [← h]; simp [ev]
  have hpos : 0 ≤ Core.adicAbs2 p t ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
  rw [e]
  refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F p _ _).trans (max_le ?_ ?_)
  · refine adic_abs_sum_le p _ _ _ hpos fun j hj => ?_
    rw [adicAbs_mul]
    have ha : Core.adicAbs2 p (((A j).map (ev coords5)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact adic_abs_eval2_le_one p coords5 hCoordsIntegral2 _ t ht
    calc _ ≤ 1 * Core.adicAbs2 p t ^ T' := mul_le_mul ha (hrel j hj) (AbsoluteValue.nonneg _ _) zero_le_one
      _ = _ := one_mul _
  · show Core.adicAbs2 p _ ≤ _
    rw [adicAbs_mul, adic_abs_pow]
    have hq : Core.adicAbs2 p ((Q.map (ev coords5)).eval t) ≤ 1 := by
      rw [Polynomial.eval_map]; exact adic_abs_eval2_le_one p coords5 hCoordsIntegral2 _ t ht
    calc _ ≤ Core.adicAbs2 p t ^ T' * 1 := mul_le_mul_of_nonneg_left hq hpos
      _ = _ := mul_one _

def indexFinsupp (z D1 : ℕ) (ι : Fin z → Fin D1) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => if h : k.val < z then (ι ⟨k.val, h⟩).val else 0

theorem padded_exponent_apply (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) :
    indexFinsupp z D1 ι k = if h : k.val < z then (ι ⟨k.val, h⟩).val else 0 := by
  simp [indexFinsupp]

theorem padded_exponent_injective (z D1 : ℕ) (hz : z ≤ 10) : Function.Injective (indexFinsupp z D1) := by
  intro a b h
  funext k
  have := DFunLike.congr_fun h ⟨k.val, by omega⟩
  simp only [padded_exponent_apply, k.isLt, dif_pos] at this
  exact Fin.ext this

theorem padded_exponent_le (z D1 : ℕ) (ι : Fin z → Fin D1) (k : Fin 10) : indexFinsupp z D1 ι k ≤ D1 := by
  rw [padded_exponent_apply]; split_ifs <;> omega

theorem padded_monomial_total_degree_le (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (indexFinsupp z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc _ ≤ ∑ _k : Fin 10, D1 := Finset.sum_le_sum fun k _ => padded_exponent_le z D1 ι k
    _ = 10 * D1 := by simp

theorem padded_monomial_vars_subset (z D1 : ℕ) (ι : Fin z → Fin D1) : (monomial (indexFinsupp z D1 ι) (1 : ℤ)).vars ⊆ lowerIndexFinset z := by
  rw [vars_monomial one_ne_zero]
  intro k hk
  rw [Finsupp.mem_support_iff, padded_exponent_apply] at hk
  simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h; exact hk (dif_neg h)

theorem coeff_norm_monomial_one_le (e : Fin 10 →₀ ℕ) : mvPolynomialCoeffNorm (monomial e (1 : ℤ)) ≤ 1 := by
  classical
  rw [mvPolynomialCoeffNorm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  rfl

theorem coeff_padded_monomial_sum (z D1 : ℕ) (hz : z ≤ 10) (v : (Fin z → Fin D1) → ℤ) (ringMap : Fin z → Fin D1) :
    (∑ ι, v ι • monomial (indexFinsupp z D1 ι) (1 : ℤ)).coeff (indexFinsupp z D1 ringMap) = v ringMap := by
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single ringMap (fun b _ hb => by rw [if_neg ((padded_exponent_injective z D1 hz).ne hb), mul_zero])
    (by simp)]
  simp

theorem padded_monomial_sum_vars_subset (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (indexFinsupp z D1 ι) (1 : ℤ)).vars ⊆ lowerIndexFinset z := by
  classical
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun ι _ => ?_)
  rw [smul_eq_C_mul]
  refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) (padded_monomial_vars_subset z D1 ι))

theorem padded_monomial_sum_total_degree_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) :
    (∑ ι, v ι • monomial (indexFinsupp z D1 ι) (1 : ℤ)).totalDegree ≤ 10 * D1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (padded_monomial_total_degree_le z D1 ι))

theorem padded_monomial_sum_coeff_norm_le (z D1 : ℕ) (v : (Fin z → Fin D1) → ℤ) (B : ℕ) (hWitness : ∀ ι, (v ι).natAbs ≤ B) :
    mvPolynomialCoeffNorm (∑ ι, v ι • monomial (indexFinsupp z D1 ι) (1 : ℤ)) ≤ D1 ^ z * B := by
  refine ((polynomial_sum_bounds _ _ _ _).1).trans ?_
  calc _ ≤ ∑ _ι : Fin z → Fin D1, B := Finset.sum_le_sum fun ι _ => by
        rw [smul_eq_C_mul]
        refine (coeff_norm_mul_le4 _ _).trans ?_
        calc _ ≤ (v ι).natAbs * 1 := Nat.mul_le_mul (coeffNorm_C_le _) (coeff_norm_monomial_one_le _)
          _ ≤ B := by rw [mul_one]; exact hWitness ι
    _ = D1 ^ z * B := by simp

theorem inverse_shear_vars_subset2 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shearInverse2 j c i).vars ⊆ {i, j} := by
  classical
  unfold shearInverse2
  split_ifs
  · refine (vars_sub_subset _).trans (Finset.union_subset ?_ ?_)
    · rw [vars_X]; simp
    · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; exact Finset.empty_subset _) ?_)
      rw [vars_X]; simp
  · rw [vars_X]; simp

end
end CyclicIsogenyBounds.X.KernelTestConstruction
