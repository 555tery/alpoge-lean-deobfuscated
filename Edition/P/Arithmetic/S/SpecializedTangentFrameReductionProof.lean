/- Reading edition
Combines specialization growth transfer, absolute frames, kernel smallness, invertible
rational row bounds, and spanning specialization to prove the specialized tangent-frame
reduction for number-field tuples with realized minimal polynomials.
-/

import P.Arithmetic.T.TangentVectorLinearityAndMonotonicity
import P.Arithmetic.S.SpanningUnderInvertibleRowChanges
import P.Arithmetic.D.DerivationPolynomialChainRule
import P.Arithmetic.I.ImplicitDerivativeEquivariance
import P.Arithmetic.T.TangentFrameParameterAbsorption
import P.Arithmetic.S.SpecializationRingAndSizeHelpers
import P.Vojta.D.DifferentialExtensionRowTransfer
import P.Arithmetic.S.SpecializationBoundMonotonicity

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open ArithmeticCore.V.Main7.Compatibility.ExceptionalOfLargePlaceLogJacobianSum (coordinateGeneratingPolynomial bounded_coordinate_generating_polynomial coeffPoly_eval_and_derivative eq_zero_of_val_eq_zero_of_inv_mem bounded_mono2)
open ArithmeticCore.V.Main7.Compatibility.RationalRowTransformBound (size_mono24 alg_of_size_coord_derivation alg_of_size_log_derivative alg_of_size_mono2)
open Fintype (card)

theorem specialized_tangent_frame_reduction : SpecializedTangentFrameReduction := by
  classical
  intro hDAux6 hAE hExistsE G G' hL sz evalCoeffs hTE hLE hAAux hDegreeEstimate X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : Good G := hL.1
  obtain ⟨hXs, -, g', hg', hPolyBound, hExit⟩ := id hX
  have hIndexJ : (G' g' : ℝ) ≤ J := hPolyBound.1
  have hNonzero : ¬ Exceptional2 (G' g) (X.z.val ∘ X.y) := fun h => hExit (Or.inl h)
  have hEvent : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.StronglyAdmissible G g₀ J := fun k g₀ hk h1 h2 =>
    hDAux6 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.iterate_growth_le_tower (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have hLamBound2 : G g ≤ G^[1] g := hG.growth_le_step h0
  have hLogTwo3 : G (G g) ≤ G^[2] g := hG.growth_le_step hLamBound2
  have hLogBound9 : G (G (G g)) ≤ G^[3] g := hG.growth_le_step hLogTwo3
  have hLogBound4 : G (G (G (G g))) ≤ G^[4] g := hG.growth_le_step hLogBound9
  have hgLe : ∀ b, b ≤ G b := fun b => (hG.lowerTail b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hGOne := hgLe (G g)
  have hGSq := hgLe (G (G g))
  obtain ⟨A, hYAux6, hTB, hExpandEq⟩ := hAE X g hXs
  set Y : GaussianRayAgreement := A.chart2
  have hAtomCount2 : ∀ e f, AlgOfSize2 e Y.y f ↔ AlgOfSize2 e X.y f := fun e f => by
    simpa using (hExpandEq X.K id e).2 f
  have hExceptionalIff : ∀ e, Exceptional2 e (X.z.val ∘ Y.y) ↔ Exceptional2 e (X.z.val ∘ X.y) := fun e => (hExpandEq ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := hYAux6.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have hYBound22 : ∀ e, 2 * g ≤ e → Y.Size2 e := fun e he => size_mono24 hYAux6 he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => coordinateGeneratingPolynomial (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have hdeg : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    coeffPoly_eval_and_derivative (minpoly ℚ (x l)) (finrank ℚ F + 1) (hdeg l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, hOver, hD, hx', hVal2, hgen⟩ := hTE Y (G g) ι F x f (hYBound22 _ (by omega))
    (fun l => bounded_mono2 (by omega) (bounded_coordinate_generating_polynomial _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have hContainsBounded : ∀ e, G g ≤ e → e ≤ G^[97] g → ContainsAlgebraicElementsOfSize e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      hNonzero (HeightBoundAssembly.exceptional_mono ((hExceptionalIff _).1 h) (hL.le (hG.growth_le_step h2) (by norm_num)))
  have hyAlgIndep : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    hYAux6.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : IndependentParameterField := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, hyAlgIndep⟩
  have hKAux6 : ContainsAlgebraicElementsOfSize (G^[4] g) E₁.y z :=
    hContainsBounded _ (hG.up hLamBound2 (by norm_num)) (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hFamilySubset : ∀ p e, e ≤ G^[4] g → AlgOfSize2 e E₁.y p → p ∈ z.A := fun p e he hp =>
    hKAux6 p (alg_of_size_mono2 hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => hFamilySubset _ _ (hG.up hLogTwo3 (by norm_num)) (hx' l).1
  have hXAction : ContainsAlgebraicElementsOfSize (G^[7] g) X.y X.z :=
    ((evalCoeffs X (G^[7] g) J).1 (hEvent 7 _ (by norm_num) (hG.le_growth_iterate 7 g) le_rfl)).2.2.2
  have hMemX3 : ∀ p e, e ≤ G^[7] g → AlgOfSize2 e Y.y p → p ∈ X.z.A := fun p e he hp =>
    hXAction p (alg_of_size_mono2 ((hAtomCount2 e p).1 hp) he)
  have hAlgSize7 : ∀ j, AlgOfSize2 (G g) Y.y (Y.w j) := fun j => alg_of_size_mono2 (hYAux6.size.2.1 j) (by omega)
  have hDerivMem7 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    hMemX3 _ _ (hG.up hLogBound9 (by norm_num)) (alg_of_size_coord_derivation sz hG (hYBound22 _ (by omega)) b (hAlgSize7 j))
  obtain ⟨Φ, N, hNBound, hNLeMul, hFewOpt, hPhi, hExp⟩ := hLE Y (G (G g)) K₁ 𝒯 (hYBound22 _ (by omega)) hOver
  have hNBound17 : N ≤ G^[3] g := hNLeMul.trans hLogBound9
  have hPhiFinsetCard : Φ.card ≤ G^[3] g := hFewOpt.1.trans hLogBound9
  have hPhiSize3 : ∀ φ : Φ, AlgOfSize2 (G^[3] g) X.y φ := fun φ =>
    alg_of_size_mono2 ((hAtomCount2 _ _).1 (hFewOpt.2 φ φ.2)) hLogBound9
  have hPhiMem11 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    hXAction φ (alg_of_size_mono2 (hPhiSize3 φ) (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  have hLogDerivMem4 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    hMemX3 _ _ (hG.iterate_mono_step 4 hLogBound9) (alg_of_size_log_derivative sz hG (hYBound22 _ (by omega)) a (hFewOpt.2 φ φ.2))
  have hStageBound : X.Admissible4 (G^[3] g) (G (G^[3] g)) J :=
    HeightBoundAssembly.GaussianRayAgreement.locally_realizable_of_iterate_bound X hDAux6 evalCoeffs hG (hG.le_growth_iterate 3 g) le_rfl
      (fun b _ => (hG.iterate_growth_le_tower (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((evalCoeffs X (G^[3] g) J).2 hStageBound φ (hPhiSize3 φ)).1 (hPhi φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, hDetAux4, hUpperEstimate⟩ := hAAux X A E Φ (G^[3] g) J (hEvent 3 _ (by norm_num) (hG.le_growth_iterate 3 g) le_rfl)
    ⟨hPhiFinsetCard, fun φ hφ => hPhiSize3 ⟨φ, hφ⟩⟩ hPhi
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (hVal2 _ (hPhiMem11 φ)).2
  have hVSpec3 : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.shiftDerivation φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (hVal2 _ (hLogDerivMem4 φ a)).2
  have hExpBound21 : ∀ l, AbcCriteria.Compatibility.LocalCoefficientRepresentationBounds N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.shiftDerivation φ a : ℚ) : F) := fun l => by
    have h := hExp F z (hContainsBounded _ (hGOne.trans hGSq) (hG.up hLogBound9 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, hVSpec3] using h
  have hUpper := hExistsE F ι Φ (Fin (X.m + X.s)) N E (mass2 E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.shiftDerivation φ) e
    hNBound hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hNBound hq))))
    hUpperEstimate hExpBound21
  haveI := 𝒯.logDeriv6
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have hYTransBasis : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 hTB
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have hETransBasis : IsTranscendenceBasis ℚ E₁.y := hYTransBasis.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have hDual : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [hOver.2] at h
      simpa [D', E₁, GaussianRayAgreement.y] using h
  have hIndexCard3 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨hlog, htan, hSpan⟩ := hDegreeEstimate E₁ (G (G g)) ι F x' D' z hETransBasis hDual
    ⟨hIndexCard3, by omega, fun l => (hx' l).1⟩ (hContainsBounded _ (hGOne.trans hGSq) (hG.up hLogBound9 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan hSpan
  have hDerivMem6 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → AlgOfSize2 (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have hFrameCond : E₁.StructuralData (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨hIndexCard3.trans hGSq, hIndexCard3.trans hGSq, fun i => ?_⟩
      show AlgOfSize2 _ E₁.y (𝒯.D b (E₁.y i))
      have h := hDual (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact hFamilySubset _ _ hLogBound4 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) hFrameCond (alg_of_size_mono2 (hx' l).1 hGSq))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' hBelowFind
    set totalVariationDistance : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = totalVariationDistance i := by
      rintro (j | u)
      · exact hVal2 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have htSpec : ∀ i, AlgOfSize2 (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact SpecializedTangentFrame.alg_of_size_map5 (algebraMap Y.K K₁) (alg_of_size_mono2 (hAlgSize7 j) (hgLe _))
      · exact (hx' l'').1
    have hP : AlgOfSize2 (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ htSpec
        ⟨f l, 1, bounded_mono2 (by omega) (bounded_coordinate_generating_polynomial _ _), SpecializedTangentFrame.bounded_one _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have hNz2 := TangentSpecialization.aeval_mem_and_val_eq2 z t₁ totalVariationDistance ht₁ (f l)
    have hZeroTerm : aeval t₁ (f l) = 0 :=
      eq_zero_of_val_eq_zero_of_inv_mem z hNz2.1 (hFamilySubset _ _ hLogBound4 hPi) (by
        rw [hNz2.2, (hfx l (x l'')).1, ← hBelowFind]
        exact minpoly.aeval ℚ (x l''))
    have hDerivative := SpecializedTangentFrame.derivation_aeval_eq_sum_pderiv22 (𝒯.D b) t₁ (f l)
    rw [hZeroTerm, map_zero] at hDerivative
    have hdBound : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact hVal2 _ (hDerivMem7 b j)
      · exact ⟨hDerivMem6 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      SpecializedTangentFrame.val_sum_mul3 z _ _ (fun i => (TangentSpecialization.aeval_mem_and_val_eq2 z t₁ totalVariationDistance ht₁ _).1) fun i => (hdBound i).1
    rw [← hDerivative, Main7.Compatibility.ExceptionalOfLargePlaceLogJacobianSum.val_zero2] at h0
    simp only [fun i => (TangentSpecialization.aeval_mem_and_val_eq2 z t₁ totalVariationDistance ht₁ (pderiv i (f l))).2, fun i => (hdBound i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have hWitness : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have hBelowFind : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine SpecializedTangentFrame.endomorphism_eq_of_implicit_deriv φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' hBelowFind) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← hBelowFind]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := hlog (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have hStrictAux : Small2 (mass2 E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact hUpper
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [hDetAux4, hNBound.ne']
  have hPhiCard : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact hPhiFinsetCard
  have hEstimate20 := SpecializedTangentFrame.quadratic_size_bound_of_lift hL hg' hNBound17 hPhiCard
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast hEstimate20
    push_cast at h
    linarith
  have hApply := SpecializedTangentFrame.add_div_le_div_of_mul_le (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.add_le_iterate 3 g; omega) (by positivity) hA
  have hMass : mass2 E ≤ (N + 1) * N := SpecializedTangentFrame.mass_le_one N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact SpecializedTangentFrame.is_tangent_vector_sum_smul _ fun b => SpecializedTangentFrame.is_tangent_vector_anti (htan (.inr b)) (by omega)
  · have h := SpecializedTangentFrame.spanning_of_invertible_row_change (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM hSpan
      (by omega) (hL.le hLogBound9 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact SpecializedTangentFrame.equivariant_rat_linear_comb (fun a b => (N : ℚ) * e a b) hWitness
  · exact SpecializedTangentFrame.small_mono22 hStrictAux (by linarith)

end ArithmeticCore.TangentBounds
