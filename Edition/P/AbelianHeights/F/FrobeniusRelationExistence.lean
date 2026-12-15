/- Reading edition
Combines Witt evaluation identities with splitting and closure hypotheses to show that a
uniform Frobenius-twisted relation holds for every suitable prime and algebraically closed
field point.
-/

module
public import P.AbelianHeights.W.WittScalingAndDenominatorClearing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly DenominatorClearing5

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem evalForm_comp (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (CoordPoly 𝒞 d₀ d')) :
    wittPolynomialEval x ρ (q.comp r) = (q.map (evalAtPoint3 x)).eval (wittPolynomialEval x ρ r) := by
  simp [wittPolynomialEval, Polynomial.map_comp, Polynomial.eval_comp]

private theorem evalForm_aeval (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (CoordPoly 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    wittPolynomialEval x ρ (aeval f G) = aeval (fun v => wittPolynomialEval x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem evalForm_aeval_cover (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    wittPolynomialEval x ρ (aeval (coordinatePolynomial2 c) G) = aeval (copyPointAt c x ρ) G :=
  evalForm_aeval x ρ _ G

private theorem witt_coeff_zero_eval (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem evalForm_of_root_condition (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      resultantDet ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (CoordPoly 𝒞 d₀ d')) :
    (evalAtPoint3 x (resultantDet (extMinpoly c) d' h)).coeff 0 = ∏ σ, (wittPolynomialEval x (ρ σ) h).coeff 0 := by
  rw [map_remainder_coeff2 _ (defining_polynomial_monic c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem wittEval_eq_zero_of_cleared (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen)) (E : CoordPoly 𝒞 d₀ d')
    (hE : aeval x (homogenizeAll E) = 0) : evalAtPoint3 x E = 0 := by
  obtain ⟨u, hu, he⟩ := exists_unit_mul_eval x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem wittEval_coeff_zero_ne_zero (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen))
    (E : CoordPoly 𝒞 d₀ d') (hE : (aeval x (homogenizeAll E)).coeff 0 ≠ 0) :
    (evalAtPoint3 x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := exists_unit_mul_eval x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem ev_frobenius_lift_x_eq_coeff_zero_pow2 [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (l : AtlasAssembly 𝒞 d₀ d') :
    ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x (wittFrobeniusSubstitution p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (wittVariables p (constantDepthTwo 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 =
      X ⟨(l, 0), by simp [constantDepthTwo]⟩ := by
    simp [wittVariables, constantDepthTwo]
  have hx : ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x (X ⟨(l, 0), by simp [constantDepthTwo]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [wittFrobeniusSubstitution, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [constantDepthTwo]

private theorem wittEval_den (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (c : Bool) :
    evalAtPoint3 x (X (den c)) = x (den c) := by
  cases c <;> simp [evalAtPoint3, dehomogenizedPoint, den, isCopyCoord, isTransitionCoord]

private theorem isUnit_coeff_of_cleared {S : Type} [Field S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x sharedDen).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (homogenizeAll (resultantDet (extMinpoly c) d'
      ((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (homogenizeAll (resultantDet (extMinpoly c) d' (homogenizerPoly c)))).coeff 0 ≠ 0) ∧
    (aeval x (homogenizeAll (resultantDet (extMinpoly true) d'
      (aeval (coordinatePolynomial2 true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (homogenizeAll scaleNorm)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [nondegeneracyPoly, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, hInnerF⟩, hMidF⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ hInnerF hMidF hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, hInnerF],
    fun c => by cases c; exacts [hGf, hMidF], hΔ, hN⟩

private theorem rootProduct_eq [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    rootContribution g a b a₀ c P x ρ =
      (wittPolynomialEval x ρ ((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c))).coeff 0 ^ (p * g * a) *
        (∑ f, (wittPolynomialEval x ρ (formCoeffPoly c f)).coeff 0 ^ p *
          ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (copyPointAt c x ρ) (P f)) ^ a *
        ((copyPointAt c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [rootContribution, evalForm_comp]
  rfl

private theorem evalForm_vanish_of_closed (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (hVanish48 : ∀ i, evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval r = 0) :
    ∑ f, wittPolynomialEval x r (formCoeffPoly c f) * aeval (copyPointAt c x r) (𝒞.W f) ^ g =
      wittPolynomialEval x r (homogenizerPoly c) ^ g := by
  have h := evalPoly_eq_zero_of_remainder_coeffs x c _ r (fun k => hVanish48 (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, evalForm_aeval_cover]

private theorem weighted_power_identity {K : Type*} [Field K] {p a b g e k₁ wp extraExp2 : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + extraExp2 = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ extraExp2) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + extraExp2)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + extraExp2 * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem ev_wittMap {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) T]
    (φ : S →ₐ[PrimeCoordinates.PrimeFieldClosure p] T) (x : CoordinateFamily p ι S) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :
    ev (PrimeCoordinates.PrimeFieldClosure p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (PrimeCoordinates.PrimeFieldClosure p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem aeval_wittMap {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem frobenius_relation_algClosed (hsplit : splittingRootsExist) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth} (hP : 𝒞.IsAdmissibleForms p g e b P)
    {R R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')}
    (hR : IsNormLiftPoly p g a b a' a₀ true P R) (hR' : IsNormLiftPoly p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (hEvalZero57 : ∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 1)) * R) =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := isUnit_coeff_of_cleared x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have hEvalZero :
      ∀ c i, evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => wittEval_eq_zero_of_cleared x hu₁ hu₂ hu₃ _ (hEvalZero57 (Sum.inl (c, i)))
  have hEvalAuxZero :
      ∀ i, evalAtPoint3 x (sharedEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => wittEval_eq_zero_of_cleared x hu₁ hu₂ hu₃ _ (hEvalZero57 (Sum.inr (Sum.inl i)))
  have hEvalFalseSide :
      x (stageFactor 0) * evalAtPoint3 x (falseSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (stageFactor 1) *
          evalAtPoint3 x (trueSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := exists_common_unit_clearDenoms_pair x hu₁ hu₂ hu₃
      (falseSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (trueSideTerm g e a a')
    have h := hEvalZero57 (Sum.inr (Sum.inr 0))
    simp only [allEquations, stageEquation, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, hSplit⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have hEvalRho : ∀ σ,
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set rhoForms : Fin d' → WittVector p S := fun σ => wittPolynomialEval x (ρ σ) transitionPoly
  set lam : Fin d' → WittVector p S := fun σ => wittPolynomialEval x (ρ σ) scalePoly
  have hEvalRestrict : ∀ σ,
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (evalAtPoint3 x)).eval (rhoForms σ) =
        0 := by
    intro σ
    have h := evalPoly_eq_zero_of_remainder_coeffs x true _ (ρ σ) (fun k => hEvalAuxZero (Sum.inl k)) (hEvalRho σ)
    rwa [evalForm_comp] at h
  have hinv : ∀ σ,
      ((inverseTransitionPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (evalAtPoint3 x)).eval (rhoForms σ) =
        ρ σ := by
    intro σ
    have h := evalPoly_eq_zero_of_remainder_coeffs x true _ (ρ σ) (fun k => hEvalAuxZero (Sum.inr (Sum.inl k))) (hEvalRho σ)
    rw [map_sub, evalForm_comp, sub_eq_zero] at h
    rw [h]
    simp [wittPolynomialEval]
  have hCopyRestrict : ∀ σ, copyPointAt false x (rhoForms σ) =
      fun v => lam σ ^ 𝒞.lossWeight v * copyPointAt true x (ρ σ) v := by
    intro σ
    funext v
    have h := evalPoly_eq_zero_of_remainder_coeffs x true _ (ρ σ) (fun k => hEvalAuxZero (Sum.inr (Sum.inr (v, k)))) (hEvalRho σ)
    rw [map_sub, evalForm_comp, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have hCoeffInj : Function.Injective fun σ => (rhoForms σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, witt_coeff_zero_eval, witt_coeff_zero_eval, hστ]
  have hRestrictInj : Function.Injective rhoForms := fun σ τ h => hCoeffInj (by simp only [h])
  have hms := multiset_eq_of_injective_roots ρ' rhoForms hRestrictInj (fun σ => by rw [← hc']; exact hEvalRestrict σ)
  have hProdReindex : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (rhoForms σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have hMapEq : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (evalAtPoint3 x) =
      ∏ σ, (Polynomial.X - Polynomial.C (rhoForms σ)) := by
    rw [hc']
    exact hProdReindex fun r => Polynomial.X - Polynomial.C r
  have hDivEq : ∀ h : Polynomial (WittVector p S),
      resultantDet ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (evalAtPoint3 x)) d' h =
        ∏ σ, h.eval (rhoForms σ) := fun h => by
    rw [hSplit h]
    exact hProdReindex fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        resultantDet ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (CoordPoly 𝒞 d₀ d')),
        (aeval x (homogenizeAll (resultantDet (extMinpoly c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (wittPolynomialEval x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := wittEval_coeff_zero_ne_zero x hu₁ hu₂ hu₃ _ hE
    rw [evalForm_of_root_condition x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have hCoeffTrueNe : ∀ σ, (wittPolynomialEval x (ρ σ) (homogenizerPoly true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have hCoeffFalseNe : ∀ σ, (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)).coeff 0 ≠ 0 :=
    hroots false rhoForms hDivEq _ (hG false)
  have hDs : ∀ σ, (wittPolynomialEval x (rhoForms σ)
      ((Polynomial.derivative (baseMinpoly false)).comp (embeddingPoly false))).coeff 0 ≠ 0 :=
    hroots false rhoForms hDivEq _ (hD false)
  have hSpanEq : Submodule.span _ (𝒞.idealGenerators : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.IsPoint2 (copyPointAt true x (ρ σ)) := by
    intro σ
    refine ⟨fun G hGMem => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (copyPointAt true x (ρ σ))).toRingHom := by
        rw [← hSpanEq]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := evalPoly_eq_zero_of_remainder_coeffs x true _ (ρ σ)
          (fun k => hEvalZero true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (hEvalRho σ)
        rw [evalForm_aeval_cover] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle hGMem)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [evalForm_aeval_cover] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (normExponent2 (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (normExponent2 (𝒞 := 𝒞) g e a)
    have h2 : normExponent2 (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.lossWeight (Sum.inl a₀) = 1 := rfl
  have hRootContrib : ∀ σ, rootContribution g a b a₀ false P x (rhoForms σ) *
      (((wittPolynomialEval x (ρ σ) ((Polynomial.derivative (baseMinpoly true)).comp
        (embeddingPoly true))).coeff 0 *
        (wittPolynomialEval x (ρ σ) (homogenizerPoly true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      rootContribution g a b a₀ true P x (ρ σ) *
      (((wittPolynomialEval x (rhoForms σ) ((Polynomial.derivative (baseMinpoly false)).comp
        (embeddingPoly false))).coeff 0 *
        (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := weighted_relation_under_scaling hP (copyPointAt true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => wittPolynomialEval x (ρ σ) (formCoeffPoly true f))
      (fun f => wittPolynomialEval x (rhoForms σ) (formCoeffPoly false f))
      (wittPolynomialEval x (ρ σ) (homogenizerPoly true)) (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)) (hCoeffTrueNe σ)
      (evalForm_vanish_of_closed x g true (hEvalZero true) (ρ σ) (hEvalRho σ))
      (by rw [← hCopyRestrict σ]; exact evalForm_vanish_of_closed x g false (hEvalZero false) (rhoForms σ) (hEvalRestrict σ))
    rw [rootProduct_eq, rootProduct_eq, hCopyRestrict σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact weighted_power_identity hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        resultantDet ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (evalAtPoint3 x (derivNormPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((wittPolynomialEval x (r σ) ((Polynomial.derivative (baseMinpoly c)).comp
          (embeddingPoly c))).coeff 0 *
          (wittPolynomialEval x (r σ) (homogenizerPoly c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [derivNormPower, evalForm_of_root_condition x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (evalAtPoint3 x (scaleNorm (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := evalForm_of_root_condition x true ρ hnorm _
  have hCoeffAux :
      (evalAtPoint3 x (trueSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((wittPolynomialEval x (ρ σ) ((Polynomial.derivative (baseMinpoly true)).comp
          (embeddingPoly true))).coeff 0 * (wittPolynomialEval x (ρ σ) (homogenizerPoly true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← wittEval_den x true]
    simp only [trueSideTerm, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have hCoeffFalse :
      (evalAtPoint3 x (falseSideTerm (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((wittPolynomialEval x (rhoForms σ) ((Polynomial.derivative (baseMinpoly false)).comp
          (embeddingPoly false))).coeff 0 *
            (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false rhoForms hDivEq, ← wittEval_den x false]
    simp only [falseSideTerm, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have hCoeffPow := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) hEvalFalseSide
  simp only [WittVector.mul_coeff_zero, hCoeffAux, hCoeffFalse] at hCoeffPow
  have hProdRoot : (∏ σ, rootContribution g a b a₀ false P x (rhoForms σ)) *
      (∏ σ, ((wittPolynomialEval x (ρ σ) ((Polynomial.derivative (baseMinpoly true)).comp
        (embeddingPoly true))).coeff 0 *
          (wittPolynomialEval x (ρ σ) (homogenizerPoly true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, rootContribution g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((wittPolynomialEval x (rhoForms σ) ((Polynomial.derivative (baseMinpoly false)).comp
        (embeddingPoly false))).coeff 0 *
          (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => hRootContrib σ
  rw [map_mul, map_mul, ev_frobenius_lift_x_eq_coeff_zero_pow2, ev_frobenius_lift_x_eq_coeff_zero_pow2,
    hR.2.2 S x ρ (fun i => hEvalZero57 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x rhoForms (fun i => hEvalZero57 (Sum.inl (false, i))) (Ne.isUnit hn₂) hMapEq]
  have hCoeffProd : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((wittPolynomialEval x (rhoForms σ) ((Polynomial.derivative (baseMinpoly false)).comp
          (embeddingPoly false))).coeff 0 *
            (wittPolynomialEval x (rhoForms σ) (homogenizerPoly false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (hCoeffFalseNe σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ hCoeffProd
  linear_combination (-((x (stageFactor 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * hProdRoot -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, rootContribution g a b a₀ false P x (rhoForms σ)) * hCoeffPow

public theorem frobenius_relation_exists : liftsAgreeFromInputs := by
  intro _ hsplit 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ hab P hP R R' hR hR' S _ _ x hEvalZero57 hunit => ?_⟩
  let φ : S →ₐ[PrimeCoordinates.PrimeFieldClosure p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (PrimeCoordinates.PrimeFieldClosure p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := frobenius_relation_algClosed hsplit hab hP hR hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [aeval_wittMap, hEvalZero57 i, map_zero])
    (by rw [aeval_wittMap, WittVector.map_coeff]; exact hunit.map φ)
  rw [ev_wittMap, ev_wittMap] at key
  exact hφ key

end ArithmeticCore.AbelianHeights2
