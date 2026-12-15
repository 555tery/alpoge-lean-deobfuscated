/- Reading edition
Combines polynomial shear identities, valuation estimates, elimination bounds and Witt
certificate transfer to establish specialization norm bounds under the remaining
hypotheses.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.D.DerivationAndTransportStatements
import P.AdditionalResults.K.KernelTestAdicSumViaHeight
import P.AdditionalResults.S.ShearCoordinateChangeLemmas
import P.AdditionalResults.C.ConstantTermAdicLogSum
import P.AdditionalResults.D.DualDerivationsAndEliminationBounds
import P.AdditionalResults.G.GenericModelConstructionAndShearTransfer
import P.AdditionalResults.E.EliminationChainAssembly
import P.AdditionalResults.F.FinitenessBranchAndShearInstances
import P.AdditionalResults.T.TaylorTailAndEliminationAdicEstimates
import P.AdditionalResults.S.SpecializedTaylorRemainderSelection
import P.AdditionalResults.H.HomogeneousRatioRepresentationsInstance
import P.AdditionalResults.C.CoefficientFiltrationAndShear
import P.AdditionalResults.Z.ZeroCoefficientForwardStep
import P.AdditionalResults.P.ParameterDerivativeCoefficientBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.SpecializationNorm

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

theorem valuation_aeval_int_le_one2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem inverse_shear_bind_shear (hBaseE : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (P : TenVarPoly) :
    bind₁ (shearInverse2 j c) (bind₁ (shearMap j c) P) = P :=
  (hBaseE 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem shear_bind_inverse_shear (hBaseE : ShearPreservesBounds) (j : Fin 10) (c : Fin 10 → ℕ) (P : TenVarPoly) :
    bind₁ (shearMap j c) (bind₁ (shearInverse2 j c) P) = P :=
  (hBaseE 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem aeval_inverse_shear_bind_shear (hBaseE : ShearPreservesBounds) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : TenVarPoly) :
    aeval (fun i => aeval η (shearInverse2 j c i)) (bind₁ (shearMap j c) P) = aeval η P := by
  have h := aeval_bind₁ η (shearInverse2 j c) (bind₁ (shearMap j c) P)
  rw [inverse_shear_bind_shear hBaseE] at h
  exact h.symm

theorem aeval_bind_inverse_shear {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : TenVarPoly) :
    aeval η (bind₁ (shearInverse2 j c) P) = aeval (fun i => aeval η (shearInverse2 j c i)) P :=
  aeval_bind₁ η (shearInverse2 j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → TenVarPoly} {η : Fin 10 → ValuedField} (hG : IsGenericModel z δ ξ m η)
    (P : TenVarPoly) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem eval_map_aeval_eq_aeval_eval {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial TenVarPoly) (u : TenVarPoly) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem homogenizedEval_aeval {R : Type} [CommRing R] (weightAt : Polynomial TenVarPoly) (η : Fin 10 → R) (U V : TenVarPoly) :
    homogenizedEval5 weightAt η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (weightAt.natDegree + 1),
        weightAt.coeff n * U ^ n * V ^ (weightAt.natDegree - n)) := by
  simp [homogenizedEval5, ev, map_sum, map_mul, map_pow]

theorem valuation_jInvariant_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (jInvariantFromQR y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem recover_coordinates_of_linear_pair {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → TenVarPoly} (hLP : IsBoundedLinearCoordChange δ lam mu)
    (ξ x : Fin 10 → F) (hInverse7 : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext hInverse7] at h
  exact h.symm

theorem aeval_bind_eq {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → TenVarPoly)
    (hInverse7 : ∀ i, aeval ξ (lam i) = x i) (P : TenVarPoly) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext hInverse7]

theorem aeval_first_coordinate_difference2 {F : Type} [Field F] (y q : Fin 5 → F) : aeval (jInvariantFromQR y q) firstCoordinateDifference = q 0 - y 0 := by
  simp only [firstCoordinateDifference, secondBlockVariable, firstBlockVariable, map_sub, aeval_X, jInvariantFromQR, Fin.append_left, Fin.append_right]

theorem difference_eq_aeval_substitution {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (lam : Fin 10 → TenVarPoly) (η : Fin 10 → ValuedField) :
    firstCoordGap lam η = aeval η (bind₁ lam firstCoordinateDifference) := by
  simp [firstCoordGap, secondBlockPoint, firstHalfEval, firstCoordinateDifference, secondBlockVariable, firstBlockVariable]

theorem holds_after_forward_step_mono {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.holdsAfterForwardStep y M) : Core.holdsAfterForwardStep y M' := by
  intro i hi
  obtain ⟨G, hG, hLe, hD⟩ := hL i hi
  exact ⟨G, hG, hLe.trans h, hD⟩

theorem shear_vars_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shearMap j c i).vars ⊆ {i, j} := by
  unfold shearMap
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : TenVarPoly) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem inverse_shear_vars_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shearInverse2 j c i).vars ⊆ {i, j} := by
  unfold shearInverse2
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : TenVarPoly).vars ⊆ (X i : TenVarPoly).vars ∪ (C (c i : ℤ) * X j : TenVarPoly).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : TenVarPoly) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem bind_vars_subset_initial_segment (f : Fin 10 → TenVarPoly) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : TenVarPoly) (hP : P.vars ⊆ lowerIndexFinset z) :
    (bind₁ f P).vars ⊆ lowerIndexFinset z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [lowerIndexFinset, hj]

theorem combined_elimination_coeff_zero (lam : Fin 10 → TenVarPoly) (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly) :
    (combinedEliminationPolynomial lam μ T' c N weightAt α β').coeff 0 =
      C (((T' + μ).factorial ^ weightAt.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * weightAt.leadingCoeff) := by
  unfold combinedEliminationPolynomial
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range weightAt.natDegree,
      (Polynomial.C (weightAt.coeff (weightAt.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (weightAt.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem delta_pow_le_core_bound (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.towerBound4 K := by
  unfold Core.towerBound4
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem two_mul_pow_le_pow_succ (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem log_integer_le_height_term_add_bound (I H d IsKernelWeight : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (hnNonneg : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < IsKernelWeight) : I ≤ H / d / IsKernelWeight + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hnNonneg
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_two_pow_le E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have hRatioNonneg : 0 ≤ H / d / IsKernelWeight := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end CyclicIsogenyBounds.X.SpecializationNorm

namespace CyclicIsogenyBounds.X

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E Height

attribute [local irreducible] CyclicIsogenyBounds.Core.towerBound4

theorem assemble_specialization_norm_bounds (hFirst10 : GenericModelExists) (hSecond6 : GenericModelShearTransfer) (hThird5 : DualDerivationsExistUnique) (hFourth5 : GenericNonvanishing) (hFifth2 : HeightBoundFromDerivations) (hAuxBound26 : PureShimura2)
    (hLR : BoundedDifferenceRelation) (hContTheta : ShearWithNonzeroDerivative) (exists_nonzero_iterate : CyclicIsogenyBounds.M.UniqueDerivativeDecomposition) (hIsogeny : CyclicIsogenyBounds.M.hwLe) (hFiveLeM : CyclicIsogenyBounds.M.keyEstimate)
    (hX1 : boundConstant) (hX2 : hTwoLeX2) (hLeading3 : EliminationStatement2) (hCubeAux4 : WittHenselTaylorTailBound) (hCubeBound10 : EliminationPolynomialAdicBound) (hSixth3 : BoundedKernelTestConstruction) : HeightBoundStatement3 := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m hKLeDelta hDeltaUpper hS hNonvanish hlm hm
  classical
  have hBaseE := CyclicIsogenyBounds.E.noetherian_points
  have hCoreX := CyclicIsogenyBounds.X.constant_term_adic_sum_bound
  have hδ : 1024 ≤ δ := hK.trans hKLeDelta
  have hK1 : 1 ≤ K := by omega
  have hPowLeBound : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.towerBound4 K := fun e he =>
    SpecializationNorm.delta_pow_le_core_bound K δ e hK1 hDeltaUpper he
  have hPowMono : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hTwoPowLe : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => SpecializationNorm.two_mul_pow_le_pow_succ δ a (by omega)
  have hRankPos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hKPos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hLogHeightNonneg : 0 ≤ Height.logHeight (Core.jointHeightCoordinates y q) := logHeight_nonneg _
  have hXiEval : ∀ i, ξ i = aeval (jInvariantFromQR y q) (mu i) := SpecializationNorm.recover_coordinates_of_linear_pair hS.2.1 ξ (jInvariantFromQR y q) hS.2.2.1
  have hValLeOne : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [hXiEval i]
    exact SpecializationNorm.valuation_aeval_int_le_one2 w _ (SpecializationNorm.valuation_jInvariant_le_one w y q hy' hq') _
  have hBindEval : aeval ξ (bind₁ lam firstCoordinateDifference) = q 0 - y 0 := by
    rw [SpecializationNorm.aeval_bind_eq ξ (jInvariantFromQR y q) lam hS.2.2.1, SpecializationNorm.aeval_first_coordinate_difference2]
  obtain ⟨ValuedField, _, _, η, hη⟩ := hFirst10 F (jInvariantFromQR y q) z δ ξ lam mu m hδ hS
  obtain ⟨hResult5, hCoeffEq14, hDegBound10, hLamEta, hEtaSpec, -⟩ := hFourth5 F y q hy hq ht z δ ξ lam mu m hδ hS hNonvanish ValuedField η hη
  have hDerivUnique2 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ ValuedField ValuedField, IsDualDerivationOn z η d i :=
    hThird5 F ValuedField z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ ValuedField ValuedField := fun i =>
    if h : i.val < z then (hDerivUnique2 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (hDerivUnique2 i h).exists.choose_spec
  by_cases hZeroCoords2 : ∀ i : Fin 10, i.val < z → d i (firstHalfEval lam η 0) = 0
  · left
    have h := hFifth2 F y q z δ ξ lam mu m ValuedField η d hδ hS hη hd hZeroCoords2
    have hΘ : degreeBound22 δ ≤ Core.towerBound4 K := by
      unfold degreeBound22
      exact hPowLeBound 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at hZeroCoords2
  obtain ⟨i0, hi0, hIndexSpec3⟩ := hZeroCoords2
  have hzLeTen : z ≤ 10 := hS.1
  have hOneLeZ : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, hNBound, hNatDeg, hContN, hNEtaLower⟩ := hLR F y q ht z δ ξ lam mu m hδ hS ValuedField η hη
  have hMapEval : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← hBindEval, SpecializationNorm.eval_map_aeval_eq_aeval_eval]
    apply SpecializationNorm.transfer hη
    rw [← SpecializationNorm.eval_map_aeval_eq_aeval_eval, ← SpecializationNorm.difference_eq_aeval_substitution]
    exact hNEtaLower

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with hNatAbs
    have hnNonneg : n0 ≠ 0 := by
      intro h
      apply hNBound
      rw [hC, h, map_zero]
    have hI := hCoreX F S ξ (q 0 - y 0) N n0 hnNonneg hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨hValLeOne w' hy' hq', ht', ?_⟩
      rw [hMapEval]
      simp only [Core.adicAbs2, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (hContN 0).2.2
      rw [hC, Bounds20.coeff_norm_const] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact SpecializationNorm.log_integer_le_height_term_add_bound _ _ _ _ n0 (δ ^ 312) (Core.towerBound4 K) hI hn (hPowLeBound 312 (by norm_num)) hnNonneg
      hLogHeightNonneg hRankPos hKPos

  have hCoeffDegPos : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, hc1Spec, -, hShearDeg, hShearSpec2⟩ := hContTheta F z δ ξ m ValuedField η hη w hw (firstHalfEval lam η 0) d hd
    ⟨i0, hi0, hIndexSpec3⟩ (N.coeff 0) (hContN 0).1 hCoeffDegPos
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (hc1Spec i).trans (by have := (hContN 0).2.1; omega)
  let xiNew := inverseShearPoint w c1 ξ
  let lamNew := shearPolynomialFamily w c1 lam
  let abs_mu_le_one := composeInverseShear w c1 mu
  let m1 := shearPolynomialFamily w c1 m
  let etaNew : Fin 10 → ValuedField := fun i => aeval η (shearInverse2 w c1 i)
  have hS1 : IsEliminationSetup (jInvariantFromQR y q) z δ xiNew lamNew abs_mu_le_one m1 :=
    (hAuxBound26 F (jInvariantFromQR y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have hXiEval2 : ∀ i, aeval xiNew (lamNew i) = jInvariantFromQR y q i := hS1.2.2.1
  have hXiSpec : IsGenericModel z δ xiNew m1 etaNew := hSecond6 F ValuedField z δ ξ m η w c1 hwz hη
  have hEvalBind : ∀ P : TenVarPoly, aeval etaNew (bind₁ (shearMap w c1) P) = aeval η P := fun P =>
    SpecializationNorm.aeval_inverse_shear_bind_shear hBaseE η w c1 P
  have hShearEval : ∀ P : TenVarPoly, aeval xiNew (bind₁ (shearMap w c1) P) = aeval ξ P := fun P =>
    SpecializationNorm.aeval_inverse_shear_bind_shear hBaseE ξ w c1 P
  have hy1 : firstHalfEval lamNew etaNew = firstHalfEval lam η := funext fun i => hEvalBind _
  have hLamEtaEq : secondBlockPoint lamNew etaNew = secondBlockPoint lam η := funext fun i => hEvalBind _
  have hGapEq : firstCoordGap lamNew etaNew = firstCoordGap lam η := by simp only [firstCoordGap, hy1, hLamEtaEq]
  have hDerivUnique : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ ValuedField ValuedField, IsDualDerivationOn z etaNew d i :=
    hThird5 F ValuedField z δ xiNew m1 etaNew hXiSpec
  let d1 : Fin 10 → Derivation ℚ ValuedField ValuedField := fun i =>
    if h : i.val < z then (hDerivUnique i h).exists.choose else 0
  have hDerivNew : ∀ i : Fin 10, i.val < z → IsDualDerivationOn z etaNew (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (hDerivUnique i h).exists.choose_spec
  have hDerivNeZero2 : d1 w (firstHalfEval lamNew etaNew 0) ≠ 0 := by
    rw [hy1]
    exact hShearSpec2 (d1 w) (hDerivNew w hwz)
  by_cases hEvalZero34 : ∀ i : Fin 10, i.val < z → CyclicIsogenyBounds.M.DerivationCoordinateFormula (d1 i) (firstHalfEval lamNew etaNew) 0
  · right; left
    exact SpecializationNorm.holds_after_forward_step_mono y _ _ (hPowLeBound 14 (by norm_num))
      (hIsogeny F y q hy hq ht z δ xiNew lamNew abs_mu_le_one m1 hδ hOneLeZ hS1 ValuedField etaNew d1 hXiSpec (by rw [hy1]; exact hResult5)
        hDerivNew w hw hDerivNeZero2 hEvalZero34)
  push Not at hEvalZero34
  obtain ⟨indexOne, hi1, hIndexBound10⟩ := hEvalZero34
  obtain ⟨n, hn, -⟩ := exists_nonzero_iterate ValuedField (d1 indexOne) (firstHalfEval lamNew etaNew) (by rw [hy1]; exact hLamEta)
  obtain ⟨n', hn', -⟩ := exists_nonzero_iterate ValuedField (d1 indexOne) (secondBlockPoint lamNew etaNew) (by rw [hLamEtaEq]; exact hEtaSpec)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact hIndexBound10 hn
  have hAuxResult3 := hFiveLeM F y q hy hq ht z δ xiNew lamNew abs_mu_le_one m1 hδ hOneLeZ hS1 ValuedField etaNew d1 hXiSpec
    ⟨by rw [hy1]; exact hResult5, by rw [hLamEtaEq]; exact hCoeffEq14⟩ hDerivNew w hw hDerivNeZero2 indexOne hi1 n n' hn hn' hnn
  let shearHom : TenVarPoly →+* TenVarPoly := (bind₁ (shearMap w c1)).toRingHom
  let N' := N.map shearHom
  have hCoeffMap : ∀ i, N'.coeff i = bind₁ (shearMap w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have hDegBound := fun H => hBaseE 10 w c1 (δ ^ 14 + 1) hc1 H
  have hCoeffDeg2 : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [hCoeffMap, (hDegBound _).1]
    exact (hContN i).2.1
  have hCoeffHeight5 : ∀ i, mvPolynomialCoeffNorm (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [hCoeffMap]
    calc _ ≤ mvPolynomialCoeffNorm (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (hDegBound _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (hContN i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (hContN i).2.1
  have hCoeffVars : ∀ i, (N'.coeff i).vars ⊆ lowerIndexFinset z := fun i => by
    rw [hCoeffMap]
    exact SpecializationNorm.bind_vars_subset_initial_segment _ z w hwz (SpecializationNorm.shear_vars_subset w c1) _ (hContN i).1
  have hLeadCoeff2 : IsLeadingNonconstant w (N'.coeff 0) := by
    rw [hCoeffMap]
    exact hShearDeg
  have hNatDegLe2 : N'.natDegree ≤ eliminationOrder δ := Polynomial.natDegree_map_le.trans hNatDeg
  have hRootEval3 : (N'.map (ev xiNew)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev xiNew).comp shearHom = ev ξ := RingHom.ext fun P => hShearEval P
    rw [this]
    exact hMapEval
  have hEvalNeZero13 : firstCoordGap lamNew etaNew ≠ 0 := by
    rw [hGapEq]
    exact hDegBound10
  obtain ⟨c, hc, hcSpec, hCoeffSpec3⟩ := hX1 F z δ xiNew lamNew m1 hδ ValuedField etaNew hXiSpec w hw (N'.coeff 0) hLeadCoeff2
    (hCoeffDeg2 0) hEvalNeZero13 hAuxResult3
  obtain ⟨weightAt, hPSpec, hPdeg, hPolySpec2, hPAux, hcop⟩ := hX2 F y q z δ xiNew lamNew abs_mu_le_one m1 hδ hS1 ValuedField etaNew hXiSpec
    w hw (N'.coeff 0) hLeadCoeff2 (hCoeffDeg2 0) c hc hEvalNeZero13 hcSpec (fun nu π hp h0 => (hCoeffSpec3 nu π hp h0).2)
  have hLeadDeg2 : weightAt.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg weightAt.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have hLeadHeight : mvPolynomialCoeffNorm weightAt.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => mvPolynomialCoeffNorm (weightAt.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ weightAt.natDegree)).trans hPolySpec2
  obtain ⟨α, β', hValAlpha, hValBeta, hAlphaMem, hBetaMem, hDegAlpha, hBetaDeg, hFamilySpec, hNormPos, hBetaMemSet, hBezout6⟩ :=
    hLeading3 z δ w hw hδ (N'.coeff 0) weightAt.leadingCoeff hLeadCoeff2 (hCoeffDeg2 0) (hCoeffHeight5 0) (hPSpec _) hLeadDeg2
      hLeadHeight hcop
  have hResultant : homogenizedEval5 weightAt xiNew ((q 0 - y 0) ^ finalDegreeBound δ) (aeval (jInvariantFromQR y q) (combinedTaylorRemainder (finalDegreeBound δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ finalDegreeBound δ = aeval xiNew ((bind₁ lamNew firstCoordinateDifference) ^ finalDegreeBound δ) := by
      rw [map_pow, SpecializationNorm.aeval_bind_eq xiNew _ lamNew hXiEval2, SpecializationNorm.aeval_first_coordinate_difference2]
    have e2 : aeval (jInvariantFromQR y q) (combinedTaylorRemainder (finalDegreeBound δ) c) = aeval xiNew (bind₁ lamNew (combinedTaylorRemainder (finalDegreeBound δ) c)) :=
      (SpecializationNorm.aeval_bind_eq xiNew _ lamNew hXiEval2 _).symm
    rw [e1, e2, SpecializationNorm.homogenizedEval_aeval]
    apply SpecializationNorm.transfer hXiSpec
    rw [← SpecializationNorm.homogenizedEval_aeval, map_pow, ← SpecializationNorm.difference_eq_aeval_substitution]
    exact hPAux

  have hValuation4 : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (xiNew i) ≤ 1 := by
    intro w' hy' hq' i
    exact SpecializationNorm.valuation_aeval_int_le_one2 w' ξ (hValLeOne w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.towerBound4 K, Core.TaylorCongruence w' y q T) → ∀ T', 1 ≤ T' →
      T' + finalDegreeBound δ ≤ Core.towerBound4 K → ∀ w' ∈ S,
      Core.adicAbs2 w' (((combinedEliminationPolynomial lamNew (finalDegreeBound δ) T' c N' weightAt α β').map (ev xiNew)).eval (q 0 - y 0)) ≤
        Core.adicAbs2 w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' hDepthLe5 w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact hCubeBound10 F w' y q xiNew lamNew hXiEval2 (hValuation4 w' hy' hq') (finalDegreeBound δ) T' c N' weightAt α β' ht hRootEval3 hResultant
      (hCubeAux4 F w' y q (finalDegreeBound δ) T' c hT' ht (hSt w' hw' _ hDepthLe5))
  have hExpLe11 : 1 + finalDegreeBound δ ≤ δ ^ 29 := by
    unfold finalDegreeBound
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := hTwoPowLe 28
    omega
  have hPolyNatDeg : weightAt.natDegree ≤ δ ^ 43 := by
    have := hPdeg weightAt.natDegree le_rfl
    omega
  by_cases hConstCase : (α * N'.coeff 0 + β' * weightAt.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hConstCase
    set nb : ℤ := (α * N'.coeff 0 + β' * weightAt.leadingCoeff).coeff 0 with hNbDef
    have hnb : nb ≠ 0 := by
      intro h
      apply hAlphaMem
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + finalDegreeBound δ).factorial ^ weightAt.natDegree : ℕ) : ℤ) * nb with hNatAbs
    have hnNonneg : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have hCoeffZero : (combinedEliminationPolynomial lamNew (finalDegreeBound δ) 1 c N' weightAt α β').coeff 0 = C n0 := by
      rw [SpecializationNorm.combined_elimination_coeff_zero, hC, hNatAbs, map_mul]
    have hBoundLeK : 1 + finalDegreeBound δ ≤ Core.towerBound4 K := hExpLe11.trans (hPowLeBound 29 (by norm_num))
    have hI := hCoreX F S xiNew (q 0 - y 0) (combinedEliminationPolynomial lamNew (finalDegreeBound δ) 1 c N' weightAt α β') n0 hnNonneg hCoeffZero
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨hValuation4 w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl hBoundLeK w' hw'
        rwa [pow_one] at h)
    have hNbBound : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := hBezout6
      rw [hC, Bounds20.coeff_norm_const] at h
      exact h
    have hFactLe : (1 + finalDegreeBound δ).factorial ≤ 2 ^ ((1 + finalDegreeBound δ) * (1 + finalDegreeBound δ)) := by
      calc (1 + finalDegreeBound δ).factorial ≤ (1 + finalDegreeBound δ) ^ (1 + finalDegreeBound δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + finalDegreeBound δ)) ^ (1 + finalDegreeBound δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + finalDegreeBound δ) * (1 + finalDegreeBound δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + finalDegreeBound δ) * (1 + finalDegreeBound δ) * weightAt.natDegree + δ ^ 1530 ≤ Core.towerBound4 K := by
      have h1 : (1 + finalDegreeBound δ) * (1 + finalDegreeBound δ) * weightAt.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul hExpLe11 hExpLe11) hPolyNatDeg
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact hPowMono _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := hTwoPowLe 1530
      exact le_trans (by omega) (hPowLeBound 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + finalDegreeBound δ) * (1 + finalDegreeBound δ) * weightAt.natDegree + δ ^ 1530) := by
      rw [hNatAbs, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hFactLe _) hNbBound
    rw [← Finset.sum_div] at hI ⊢
    exact SpecializationNorm.log_integer_le_height_term_add_bound _ _ _ _ n0 _ (Core.towerBound4 K) hI hn hE hnNonneg hLogHeightNonneg hRankPos hKPos
  have hDegPos : 0 < (α * N'.coeff 0 + β' * weightAt.leadingCoeff).totalDegree := Nat.pos_of_ne_zero hConstCase
  obtain ⟨T', hTPrimeSpec, hD0, hT', hTrivDeg, trivPoly, hTrivVars, hTrivNeZero, hTrivEval, hTrivEvalNe, hTrivHeight⟩ :=
    hSixth3 F y q z δ K xiNew lamNew abs_mu_le_one m1 hK hKLeDelta hS1 w hw c1 hc1 c N' weightAt α β' hc hLeadCoeff2 hNatDegLe2
      (fun i => ⟨hCoeffVars i, hCoeffDeg2 i, hCoeffHeight5 i⟩) hPSpec hPdeg hPolySpec2 hValAlpha hValBeta hDegAlpha hBetaDeg hNormPos hBetaMemSet
      hBetaMem hDegPos hFamilySpec hRootEval3
  right; right
  intro S hSt
  have hBindDeg : (bind₁ (shearInverse2 w c1) trivPoly).totalDegree ≤ hTPrimeSpec := by
    rw [(hDegBound trivPoly).2.1]
    exact hTrivEval
  have hBindNeZero : bind₁ (shearInverse2 w c1) trivPoly ≠ 0 := by
    intro h
    apply hTrivVars
    rw [← SpecializationNorm.shear_bind_inverse_shear hBaseE w c1 trivPoly, h, map_zero]
  have hBindVars : (bind₁ (shearInverse2 w c1) trivPoly).vars ⊆ lowerIndexFinset z :=
    SpecializationNorm.bind_vars_subset_initial_segment _ z w hwz (SpecializationNorm.inverse_shear_vars_subset w c1) _ hTrivNeZero
  have hEvalShear : aeval ξ (bind₁ (shearInverse2 w c1) trivPoly) = aeval xiNew trivPoly := SpecializationNorm.aeval_bind_inverse_shear ξ w c1 trivPoly
  have hEvalNeZero : aeval ξ (bind₁ (shearInverse2 w c1) trivPoly) ≠ 0 := hNonvanish _ hBindNeZero hBindVars hTrivEvalNe
  have hOneLeT : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hDepthLe5 : T' + finalDegreeBound δ ≤ Core.towerBound4 K := by
    have h1 : finalDegreeBound δ ≤ δ ^ 673 := by
      unfold finalDegreeBound
      exact hPowMono _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := hTwoPowLe 673
    exact le_trans (by omega) (hPowLeBound 674 (by norm_num))
  have hValBound : ∀ w' ∈ S, Core.adicAbs2 w' (aeval ξ (bind₁ (shearInverse2 w c1) trivPoly)) ≤
      Core.adicAbs2 w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [hEvalShear]
    exact hTrivHeight w' (hValuation4 w' hy' hq') (hR S hSt T' hOneLeT hDepthLe5 w' hw')
  have h5 := kernel_test_adic_sum_bound F y q ξ δ lam mu hS.2.1 hS.2.2.1 K hTPrimeSpec T' _ S hK1 hKLeDelta hD0 hT' hBindDeg hTrivEvalNe
    hEvalNeZero hValBound
  have hTwoBoundLe : 2 * degreeBound22 δ ≤ Core.towerBound4 K := by
    unfold degreeBound22
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := hTwoPowLe 20000
    exact h.trans (hPowLeBound 20001 (by norm_num))
  have hCoordSum : 2 * (degreeBound22 δ : ℝ) ≤ (Core.towerBound4 K : ℝ) := by exact_mod_cast hTwoBoundLe
  linarith


theorem specialization_norm_bounds (hFiveLeM : CyclicIsogenyBounds.M.keyEstimate) (hX2 : hTwoLeX2) (hSixth3 : BoundedKernelTestConstruction) : HeightBoundStatement3 :=
  assemble_specialization_norm_bounds CyclicIsogenyBounds.E.generic_model_exists_holds CyclicIsogenyBounds.E.generic_shear_transfer_holds CyclicIsogenyBounds.E.exists_unique_dual_derivation CyclicIsogenyBounds.E.generic_nonvanishing CyclicIsogenyBounds.E.height_bound_from_derivations
    CyclicIsogenyBounds.X.finiteness_branch_proof CyclicIsogenyBounds.X.bounded_difference_relation CyclicIsogenyBounds.X.exists_shear_with_nonzero_derivative CyclicIsogenyBounds.M.exists_unique_decomposition CyclicIsogenyBounds.M.main_M hFiveLeM
    CyclicIsogenyBounds.X.main_valuation_bound hX2 CyclicIsogenyBounds.X.elimination_holds CyclicIsogenyBounds.X.witt_hensel_taylor_tail_bound2 CyclicIsogenyBounds.X.elimination_polynomial_adic_bound2 hSixth3

end CyclicIsogenyBounds.X
