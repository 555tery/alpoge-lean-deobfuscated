/- Reading edition
Uses universal Witt variables and compatibility with truncation and scalar extension to
descend bounded representations from generic evaluations on charts with W = X.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_iff_coeff_eq4 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem witt_map_eval_params_vars {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (evaluationHom2 c x P) =
      evaluationHom2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (evaluationHom2 c x) =
      evaluationHom2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluationHom2]
    · intro v
      cases v <;> simp [evaluationHom2]
  exact RingHom.congr_fun h P

private theorem truncate_eval_params_vars_congr {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evaluationHom2 c x P) = WittVector.truncate n (evaluationHom2 c x' P) := by
  have e : (WittVector.truncate n).comp (evaluationHom2 c x) = (WittVector.truncate n).comp (evaluationHom2 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluationHom2]
    · intro v
      cases v <;> simp [evaluationHom2, h]
  exact RingHom.congr_fun e P

private theorem truncate_eq_of_mul_eq_of_coeff_zero_ne_zero {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (hTruncD : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hTruncD]

private theorem witt_map_algebra_map2 {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_map_eval_params_vars_algebra {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (evaluationHom2 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      evaluationHom2 (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [witt_map_eval_params_vars]
  simp only [witt_map_algebra_map2]

private theorem eval_coeff_poly_zero {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalCoeffPoly c x 0 a = evaluationHom2 c x (a.coeff 0) := by
  rw [evalCoeffPoly, Polynomial.eval₂_at_zero]

private theorem ev_congr_of_coeff_eq3 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : CoordinateFamily p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : CoordPolynomial K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_map_witt_family2 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : CoordinateFamily p ι B) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, CoordinateFamily.map, WittVector.map_coeff]

private theorem ev_coord_variable {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S) (v : CoordIndex dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

private theorem ev_witt_variables {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : CoordPolynomial K dep) : ev K dep (wittVariables p dep K) Q = Q := by
  have h : (fun v : CoordIndex dep => (wittVariables p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [wittVariables, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_eval_params_vars_eq_map_universal {γ ι : Type} (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) {S : Type}
    [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x : _ →+* S)
        (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)) (c g))
          (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) P)) := by
  rw [witt_map_eval_params_vars_algebra]
  apply truncate_eval_params_vars_congr
  intro l
  rw [truncate_eq_iff_coeff_eq4]
  intro j hj
  simp [WittVector.map_coeff, wittVariables, hj]
  exact (ev_coord_variable (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem coord_dual_of_trivial_polynomial : CoordinateExistence := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨witnessD, hdU⟩ : ∃ d : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n),
      (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)) (c g))
        (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S),
      (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x witnessD := by
    intro S _ _ x
    rw [truncate_eq_iff_coeff_eq4.1 (truncate_eval_params_vars_eq_map_universal n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S),
      evalCoeffPoly c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, evalCoeffPoly, Polynomial.eval₂_X] at h
  by_cases h0 : witnessD = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have hPowersLe := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away witnessD) := IsLocalization.isDomain_localization hPowersLe
  haveI : CharP (Localization.Away witnessD) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)).injective p
  let i₀ := IsScalarTower.toAlgHom (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n) (Localization.Away witnessD)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away witnessD) hPowersLe
  let x₀ : CoordinateFamily p (σ ⊕ ν) (Localization.Away witnessD) := CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p))
  let c₀ := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)) (c g)
  have hConstCoeff : (evaluationHom2 c₀ x₀ 𝒜.D).coeff 0 = i₀ witnessD := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_map_eval_params_vars_algebra i₀ c (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ witnessD) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away witnessD) witnessD
  let u := WittVector.mkUnit (a := hu.unit) (A := evaluationHom2 c₀ x₀ 𝒜.D) (by rw [hConstCoeff, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away witnessD)) = evaluationHom2 c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : CoordinateFamily p ζ (Localization.Away witnessD) := fun i => ↑u⁻¹ * evaluationHom2 c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away witnessD) := ↑u⁻¹ * evaluationHom2 c₀ x₀ ((𝒜.β f).coeff 0)
  have hMulCoeffZero : ∀ i, evaluationHom2 c₀ x₀ 𝒜.D * Z₀ i = evaluationHom2 c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : evaluationHom2 c₀ x₀ 𝒜.D * β₀ = evaluationHom2 c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away witnessD))
  let ι₀ : Localization.Away witnessD →+* Ω₀ := (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).comp
    (algebraMap (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  have hInjective : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  letI alg : Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω₀ := (ι₀.comp (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD))).toAlgebra
  let j₀ : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hJInj : Function.Injective j₀ := hInjective
  have hEvalMap : ∀ P, evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω₀) (c g))
      (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (evaluationHom2 c₀ x₀ P) :=
    fun P => (witt_map_eval_params_vars_algebra j₀ c x₀ P).symm
  have hEvCompat : ∀ Q, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [ev_map_witt_family2]
    show j₀ (ev _ _ (CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p))) Q) = _
    rw [ev_map_witt_family2, ev_witt_variables]
  have hinj : Function.Injective (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hJInj ((hEvCompat a).symm.trans (hab.trans (hEvCompat b))))
  have hEvalEq : (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω₀) (c g)) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [hEvalMap, WittVector.map_coeff, hConstCoeff]
    intro h
    exact hu.ne_zero (hJInj (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (CoordinateFamily.map (j₀ : _ →+* Ω₀) Z₀) hinj hEvalEq
    (fun i => by (rw [eval_coeff_poly_zero, hEvalMap, hEvalMap, ← hMulCoeffZero i, map_mul]) <;> rfl)
    (by (rw [eval_coeff_poly_zero, hEvalMap, hEvalMap, ← hβ₀, ← map_mul]) <;> rfl)
  unfold evalSpace at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ζ => n) Z₀ R := by
    apply hJInj
    have e₁ := ev_map_witt_family2 (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := ev_map_witt_family2 (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD hTheta hThetaAux hβ
  obtain rfl := hΘ S _ x Θ hTheta
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  let evalX := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x
  have hφ : evalX witnessD ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away witnessD →+* S := IsLocalization.lift (M := Submonoid.powers witnessD) (g := (evalX : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away witnessD) a) = evalX a := fun a => IsLocalization.lift_eq _ a
  have hPsiAlgebraMap : ∀ r, ψ (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD) r) = algebraMap (PrimeCoordinates.PrimeFieldClosure p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n), hψ]
    exact evalX.commutes r
  let localizationMap : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] S := { ψ with commutes' := hPsiAlgebraMap }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (CoordinateFamily.map (localizationMap : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_iff_coeff_eq4]
    intro j hj
    have hu : (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [wittVariables, hj]
    show _ = localizationMap (i₀ ((wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_coord_variable (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hEvalMapS : ∀ P, evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g))
      (CoordinateFamily.map (localizationMap : _ →+* S) x₀) P = WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ P) :=
    fun P => (witt_map_eval_params_vars_algebra localizationMap c x₀ P).symm
  have hTruncEval : ∀ P, WittVector.truncate n (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ P)) := by
    intro P
    rw [← hEvalMapS]
    exact truncate_eval_params_vars_congr n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ 𝒜.D) * WittVector.map (localizationMap : _ →+* S) (Z₀ i) =
        WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, hMulCoeffZero i]
    exact truncate_eq_of_mul_eq_of_coeff_zero_ne_zero n hD (hTruncEval 𝒜.D) (hTruncEval _) ((hThetaAux i).trans (eval_coeff_poly_zero _ _ _)) h'
  have hTruncEq : WittVector.truncate n β = WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) β₀) := by
    have h' : WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ 𝒜.D) * WittVector.map (localizationMap : _ →+* S) β₀ =
        WittVector.map (localizationMap : _ →+* S) (evaluationHom2 c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact truncate_eq_of_mul_eq_of_coeff_zero_ne_zero n hD (hTruncEval 𝒜.D) (hTruncEval _) (hβ.trans (eval_coeff_poly_zero _ _ _)) h'
  have e := congrArg localizationMap hE
  rw [map_mul, map_pow, ← ev_map_witt_family2 (fun _ : σ => n) localizationMap, ← ev_map_witt_family2 (fun _ : ζ => n) localizationMap] at e
  rw [truncate_eq_iff_coeff_eq4.1 hTruncEq 0 hn,
    ev_congr_of_coeff_eq3 (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun l j hj => truncate_eq_iff_coeff_eq4.1 (hx (.inl l)) j hj),
    ev_congr_of_coeff_eq3 (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun i j hj => truncate_eq_iff_coeff_eq4.1 (hZS i) j hj)]
  exact e

end ArithmeticCore.V.PeriodRepresentation
