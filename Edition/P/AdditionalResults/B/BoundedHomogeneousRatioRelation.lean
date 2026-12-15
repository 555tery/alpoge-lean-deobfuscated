/- Reading edition
Combines degree and coefficient estimates with valuation comparisons and irreducible
factor extraction to obtain a bounded homogeneous relation whose leading coefficient
permits elimination.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.E.EliminationChainAssembly
import P.AdditionalResults.K.KroneckerSubstitutionFactorNormBound
import P.AdditionalResults.P.PredecessorFieldPolynomialFractions
import P.AdditionalResults.M.MultivariateCoefficientNormDecomposition
import P.AdditionalResults.S.SubstitutedTaylorRemainderBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.HomogeneousRatioRelation

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem factor_coeff_bound_le_two_pow (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((eliminationOrder d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      eliminationHeightBound2 z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have hDLeTwoPow : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have hOneLeD : 1 ≤ d := by omega
  have hk : eliminationOrder d ≤ d ^ 14 := by
    unfold eliminationOrder rho2
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have hElimOrderBound : eliminationOrder d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold eliminationOrder rho2
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have hOneLeDPow : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have hOneLePowProduct : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have hDegreeProductBound : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have hAuxDegreeBound : eliminationUnknownCount z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold eliminationUnknownCount
    have h1 : (eliminationOrder d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left hElimOrderBound z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : eliminationOrder d + 1 ≤ d ^ 14 := by
      unfold eliminationOrder rho2
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDegreeProductBound 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have hPowMono : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right hOneLeD (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : eliminationHeightBound2 z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold eliminationHeightBound2
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * eliminationOrder d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right hOneLeD (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul hAuxDegreeBound (Nat.add_le_add h1 hAuxDegreeBound)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := pow_le_two_pow_mul5 hDLeTwoPow 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (pow_le_two_pow_mul5 (hDegreeProductBound.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have hElimOrderSuccBound : eliminationOrder d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := pow_le_two_pow_mul5 hDLeTwoPow 14
    have : eliminationOrder d + 1 ≤ 2 ^ (d * 14) := by
      have hDPowLeTwoPow : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : eliminationOrder d < d ^ 14 := by
        unfold eliminationOrder rho2
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact two_pow_bound_mono this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((eliminationOrder d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        eliminationHeightBound2 z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul hElimOrderSuccBound (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right hOneLeD (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right hOneLeD (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right hOneLeD (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem relation_degree_le_pow (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + eliminationOrder d ≤ d ^ 43 := by
  have hk : eliminationOrder d ≤ d ^ 14 := by
    unfold eliminationOrder rho2
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem aeval_substituted_difference {ValuedField : Type} [Field ValuedField] (lam : Fin 10 → TenVarPoly) (η : Fin 10 → ValuedField) :
    aeval η (bind₁ lam firstCoordinateDifference) = firstCoordGap lam η := by
  rw [aeval_bind₁]
  simp [firstCoordinateDifference, secondBlockVariable, firstBlockVariable, firstCoordGap, secondBlockPoint, firstHalfEval]

theorem valuation_div_nonneg_of_le {ValuedField : Type} [Field ValuedField] (v : AddValuation ValuedField (WithTop ℤ)) (a b : ValuedField)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨factor, hFactor⟩ := CyclicIsogenyBounds.G.DiscreteValuationEstimates.exists_int_eq v hb
  have hDivNeZero : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := CyclicIsogenyBounds.G.DiscreteValuationEstimates.exists_int_eq v hDivNeZero
  have ha : v a = ((m + factor : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, hFactor]; rfl
  rw [hm] at h
  rw [hFactor, ha] at hab
  have h1 : factor ≤ m + factor := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem exists_irreducible_factor_in_kernel {M ValuedField : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field ValuedField] (E : M →+* ValuedField) (x : M) (hx : x ≠ 0) (hEvalZero42 : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx hEvalZero42
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, hDivisorProp⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, hDivisorProp⟩

theorem clear_ratio_power_denominator {ValuedField : Type} [Field ValuedField] (a u v : ValuedField) (hWitness : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end CyclicIsogenyBounds.X.HomogeneousRatioRelation

namespace CyclicIsogenyBounds.X

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E CyclicIsogenyBounds.X.HomogeneousRatioRelation

theorem bounded_homogeneous_ratio_relation : CyclicIsogenyBounds.X.hTwoLeX2 := by
  intro F _ _ y q z δ ξ lam mu m hδ hS ValuedField _ _ η hG w hw hThetaBounds hInput hInputAux3 c hc ht hWitness hFinalCond
  classical
  obtain ⟨hz, hLP, -, hSCond, -⟩ := hS
  obtain ⟨-, hAI, -, hGCond, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvPolynomialCoeffNorm (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, hCoeffBound, hDegreeBound, hEvalBound⟩ := substituted_taylor_bounds δ c hδ hc lam hl
  obtain ⟨b, hVarsSubset, hb, A, -, hrel⟩ := CyclicIsogenyBounds.E.integral_elimination2 z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (firstCoordinateDifference ^ finalDegreeBound δ)) (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) hSCond hud hDegreeBound hCoeffBound hEvalBound
  have hEvalSum2 : ∑ i : Fin (eliminationOrder δ + 1), aeval η (b i) * (firstCoordGap lam η ^ finalDegreeBound δ) ^ (eliminationOrder δ - i.val) *
      (aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, aeval_substituted_difference] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hGCond j (Finset.mem_filter.1 hj).2, mul_zero]
  have hExistsRename : ∀ i, ∃ b' : MvPolynomial (IsIrreducibleClosed z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using hExistsRename
  set numerator := firstCoordGap lam η ^ finalDegreeBound δ with huu2
  set denominator := aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)) with hVEq
  have hEvalCoeffs : ∀ i, (restrictedEval z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, restrictedEval, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (IsIrreducibleClosed z) ℤ := fun n =>
    if h : n ≤ eliminationOrder δ then b' ⟨eliminationOrder δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (IsIrreducibleClosed z) ℤ) :=
    ∑ n ∈ Finset.range (eliminationOrder δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have hChiCoeff2 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have hReverseCoeff : ∀ i : Fin (eliminationOrder δ + 1), B' (eliminationOrder δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have hChiNeZero : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := hVarsSubset
    intro h
    have h1 := hChiCoeff2 (eliminationOrder δ - i.val)
    rw [h, Polynomial.coeff_zero, hReverseCoeff] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have hClearDenom : denominator ^ eliminationOrder δ * (χ.map (restrictedEval z η).toRingHom).eval (numerator / denominator) =
      ∑ n ∈ Finset.range (eliminationOrder δ + 1), (restrictedEval z η).toRingHom (B' n) * numerator ^ n * denominator ^ (eliminationOrder δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact clear_ratio_power_denominator _ numerator denominator hWitness n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hExpandedSum : ∑ n ∈ Finset.range (eliminationOrder δ + 1),
      (restrictedEval z η).toRingHom (B' n) * numerator ^ n * denominator ^ (eliminationOrder δ - n) =
      ∑ i : Fin (eliminationOrder δ + 1), aeval η (b i) * numerator ^ (eliminationOrder δ - i.val) * denominator ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show eliminationOrder δ + 1 - 1 - i.val = eliminationOrder δ - i.val by omega, hReverseCoeff, hEvalCoeffs,
      show eliminationOrder δ - (eliminationOrder δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (restrictedEval z η).toRingHom).eval (numerator / denominator) = 0 := by
    have h := hClearDenom.trans (hExpandedSum.trans hEvalSum2)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hWitness)
  obtain ⟨P, hPirr, hFactorDvd, hFactorEvalZero⟩ := exists_irreducible_factor_in_kernel
    ((Polynomial.evalRingHom (numerator / denominator)).comp (Polynomial.mapRingHom (restrictedEval z η).toRingHom)) χ hChiNeZero
    (by simpa using hχφ)
  have hPEvalZero : (P.map (restrictedEval z η).toRingHom).eval (numerator / denominator) = 0 := by simpa using hFactorEvalZero
  have hEvalInjective := coordinate_eval_injective z η hAI
  have hPNatDegreePos : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at hPEvalZero
    have h2 : P.coeff 0 = 0 := hEvalInjective (by rw [map_zero (restrictedEval z η)]; exact hPEvalZero)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let renameHom : MvPolynomial (IsIrreducibleClosed z) ℤ →+* TenVarPoly := (rename (Subtype.val : IsIrreducibleClosed z → Fin 10)).toRingHom
  have hRenameInjective : Function.Injective renameHom := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, renameHom p = rename Subtype.val p := fun p => rfl
  set renamedPoly := P.map renameHom with hLeadingCoeff5
  have hRenamedCoeff : ∀ n, renamedPoly.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [hLeadingCoeff5, Polynomial.coeff_map]; rfl
  have hRenamedDegree : renamedPoly.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hRenameInjective P
  set f := (finSuccEquiv ℤ 10).symm renamedPoly with hF4
  set chiMv := (finSuccEquiv ℤ 10).symm (χ.map renameHom) with hChiMvDef
  have hff : finSuccEquiv ℤ 10 f = renamedPoly := AlgEquiv.apply_symm_apply _ _
  have hChiMvImage : finSuccEquiv ℤ 10 chiMv = χ.map renameHom := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ chiMv := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd renameHom hFactorDvd)
  have hChiMvNeZero : chiMv ≠ 0 := by
    intro h
    apply hChiNeZero
    apply Polynomial.map_injective renameHom hRenameInjective
    rw [Polynomial.map_zero, ← hChiMvImage, h, map_zero]
  have hMappedChiCoeff : ∀ n, (χ.map renameHom).coeff n =
      if h : n ≤ eliminationOrder δ then b ⟨eliminationOrder δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, hChiCoeff2]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero renameHom
  have hChiMvDegree : chiMv.totalDegree ≤ δ ^ 43 := by
    apply total_degree_le_of_fin_succ_coeff chiMv
    intro i hi
    rw [hChiMvImage, hMappedChiCoeff] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨eliminationOrder δ - i, by omega⟩).2.1
      have := relation_degree_le_pow δ hδ
      omega
    · exact absurd rfl hi
  have hFactorBound := CyclicIsogenyBounds.G.mvPolynomial_factor_coeffNorm_bound (δ ^ 43) f chiMv hChiMvNeZero hdvd hChiMvDegree
  have hCoeffSizeBound : ∀ n, mvPolynomialCoeffNorm ((χ.map renameHom).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * eliminationHeightBound2 z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [hMappedChiCoeff]
    split_ifs with h
    · refine (coeff_norm_le_card_mul_bound _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact support_card_le_of_degree_sum_le _ _ (hb _).2.1
    · simp [mvPolynomialCoeffNorm]
  have hMappedChiDegree : (χ.map renameHom).natDegree ≤ eliminationOrder δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hMappedChiCoeff, dif_neg (by omega)]
  have hChiMvSize : mvPolynomialCoeffNorm chiMv ≤ (eliminationOrder δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * eliminationHeightBound2 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [coeff_norm_eq_sum_fin_succ_range chiMv, hChiMvImage]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map renameHom).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * eliminationHeightBound2 z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => hCoeffSizeBound n
      _ = ((χ.map renameHom).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * eliminationHeightBound2 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hFNeZero : f ≠ 0 := fun h => hChiMvNeZero (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have hFactorDegree : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => hChiMvNeZero (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain hFNeZero hg0
    rw [← hg] at this
    omega
  obtain ⟨sourcePoly, hRenameEq⟩ := exists_rename_eq_of_vars_subset_range hThetaBounds (Subtype.val : IsIrreducibleClosed z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := hInput.1.1 hj
      simp only [indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField),
      CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) v π → 0 < v (restrictedEval z η sourcePoly) → 0 ≤ v (numerator / denominator) := by
    intro v π hvp hpos
    have e : restrictedEval z η sourcePoly = aeval η hThetaBounds := by rw [← hRenameEq, restrictedEval, aeval_rename]; rfl
    rw [e] at hpos
    exact valuation_div_nonneg_of_le v numerator denominator hWitness (hFinalCond v π hvp hpos)
  have hcop := irreducible_root_valuation_relation z η w hw hAI hfin P hPirr hPNatDegreePos (numerator / denominator) hPEvalZero sourcePoly hN'
  refine ⟨renamedPoly, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [hRenamedCoeff] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [lowerIndexFinset, j.2]
  · intro n hn
    by_cases hc0 : renamedPoly.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : renamedPoly.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← coeff_norm_eq_sum_fin_succ_range f]
    refine hFactorBound.trans ((Nat.mul_le_mul_left _ hChiMvSize).trans (factor_coeff_bound_le_two_pow δ z hδ hz))
  · unfold homogenizedEval5
    rw [hRenamedDegree]
    have h1 : denominator ^ P.natDegree * (P.map (restrictedEval z η).toRingHom).eval (numerator / denominator) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (renamedPoly.coeff n) * numerator ^ n * denominator ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [clear_ratio_power_denominator _ numerator denominator hWitness n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), hRenamedCoeff]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, restrictedEval, aeval_rename]
      rfl
    rw [← h1, hPEvalZero, mul_zero]
  · rw [← hRenameEq, hLeadingCoeff5, Polynomial.leadingCoeff_map_of_injective hRenameInjective]
    exact hcop

end CyclicIsogenyBounds.X
