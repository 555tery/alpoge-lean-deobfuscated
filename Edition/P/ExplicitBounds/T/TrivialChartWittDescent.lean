/- Reading edition
Uses universal Witt variables, compatibility with algebra maps and truncation to obtain a
bounded weight evaluation identity when the monic equation is X.
-/

import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_iff_coeff_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem witt_map_mv_eval {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (evalParamsAndVars c x P) =
      evalParamsAndVars (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (evalParamsAndVars c x) =
      evalParamsAndVars (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [evalParamsAndVars]) (by rintro (v | v) <;> simp [evalParamsAndVars])
  exact RingHom.congr_fun h P

private theorem truncate_mv_eval_congr {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evalParamsAndVars c x P) = WittVector.truncate n (evalParamsAndVars c x' P) :=
        by
  have e : (WittVector.truncate n).comp (evalParamsAndVars c x) =
      (WittVector.truncate n).comp (evalParamsAndVars c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [evalParamsAndVars]) (by rintro (v | v) <;> simp [evalParamsAndVars, h])
  exact RingHom.congr_fun e P

private theorem truncate_eq_of_mul_eq_of_unit {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hTruncateDEq : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hTruncateDEq]

private theorem witt_map_algebra_map {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_map_mv_eval_algebra_map {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (evalParamsAndVars
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      evalParamsAndVars (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [witt_map_mv_eval]
  simp only [witt_map_algebra_map]

private theorem poly_eval_zero_eq_mv_eval_coeff_zero {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot c x 0 a = evalParamsAndVars c x (a.coeff 0) := by
  rw [evalAtRoot, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem ev_congr_of_coeff_eq {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : CoordinateFamily p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : CoordPolynomial K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_map_witt_family {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : CoordinateFamily p ι B) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, CoordinateFamily.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ev_X_eq_coeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : CoordinateFamily p ι S) (v : CoordIndex dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem ev_witt_variables {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep K) Q = Q := by
  have h : (fun v : CoordIndex dep => (wittVariables p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [wittVariables, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_mv_eval_eq_map_universal_eval {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) {S : Type} [CommRing S]
        [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
    (x : CoordinateFamily p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x : _ →+* S)
        (evalParamsAndVars (fun g => WittVector.map
            (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
                ι => n)) (c g))
          (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) P)) := by
  rw [witt_map_mv_eval_algebra_map]
  refine truncate_mv_eval_congr n _ (fun l => truncate_eq_iff_coeff_eq.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, wittVariables, hj] using
    (ev_X_eq_coeff (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem witt_coordinate_polynomial_construction : trivialChartDescentStatement := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨witnessD, hdU⟩ : ∃ d : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n),
      (evalParamsAndVars (fun g => WittVector.map
          (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              σ ⊕ ν => n)) (c g))
        (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) :
      (evalParamsAndVars
          (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x witnessD := by
    rw [truncate_eq_iff_coeff_eq.1 (truncate_mv_eval_eq_map_universal_eval n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : witnessD = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have hPowersLe := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away witnessD) := IsLocalization.isDomain_localization hPowersLe
  have : CharP (Localization.Away witnessD) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)).injective p
  let i₀ := IsScalarTower.toAlgHom (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)
    (Localization.Away witnessD)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away witnessD) hPowersLe
  let x₀ : CoordinateFamily p (σ ⊕ ν) (Localization.Away witnessD) :=
    CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p))
  let c₀ := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)) (c g)
  have hCoeffZero2 : (evalParamsAndVars c₀ x₀ 𝒜.D).coeff 0 = i₀ witnessD := by
    have e := congrArg (WittVector.coeff · 0)
      (witt_map_mv_eval_algebra_map i₀ c (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ witnessD) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away witnessD) witnessD
  let u := WittVector.mkUnit (a := hu.unit) (A := evalParamsAndVars c₀ x₀ 𝒜.D)
    (by rw [hCoeffZero2, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away witnessD)) = evalParamsAndVars c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : CoordinateFamily p ζ (Localization.Away witnessD) := fun i =>
    ↑u⁻¹ * evalParamsAndVars c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away witnessD) :=
    ↑u⁻¹ * evalParamsAndVars c₀ x₀ ((𝒜.β f).coeff 0)
  have hMulZ (i : ζ) : evalParamsAndVars c₀ x₀ 𝒜.D * Z₀ i = evalParamsAndVars c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : evalParamsAndVars c₀ x₀ 𝒜.D * β₀ = evalParamsAndVars c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away witnessD))
  let ι₀ : Localization.Away witnessD →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).comp
      (algebraMap (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  have hInjective : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  let alg : Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω₀ :=
    (ι₀.comp (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD))).toAlgebra
  let j₀ : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have hEvalMap (P) : evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω₀) (c g))
      (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (evalParamsAndVars c₀ x₀ P) :=
    (witt_map_mv_eval_algebra_map j₀ c x₀ P).symm
  have hEvalEq (Q) :
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [ev_map_witt_family]
    change j₀ (ev _ _ (CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν =>
        n) (PrimeCoordinates.PrimeFieldClosure p))) Q) =
      _
    rw [ev_map_witt_family, ev_witt_variables]
  have hinj : Function.Injective
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hInjective ((hEvalEq a).symm.trans (hab.trans (hEvalEq b))))
  have hEvalD : (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω₀) (c g))
      (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [hEvalMap, WittVector.map_coeff, hCoeffZero2]
    exact fun h => hu.ne_zero (hInjective (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (CoordinateFamily.map (j₀ : _ →+* Ω₀) Z₀) hinj hEvalD
    (fun i => by rw [poly_eval_zero_eq_mv_eval_coeff_zero, hEvalMap, hEvalMap, ← hMulZ i, map_mul]; rfl)
    (by rw [poly_eval_zero_eq_mv_eval_coeff_zero, hEvalMap, hEvalMap, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from hInjective)
    have e₁ := ev_map_witt_family (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := ev_map_witt_family (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD hFirstCond hSecondCond hβ => ?_⟩
  rw [hW, evalAtRoot, Polynomial.eval₂_X] at hFirstCond
  subst hFirstCond
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  let evalX := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x
  have hφ : evalX witnessD ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away witnessD →+* S :=
    IsLocalization.lift (M := Submonoid.powers witnessD) (g := (evalX : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away witnessD) a) = evalX a := IsLocalization.lift_eq _ a
  let liftHom : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (PrimeCoordinates.PrimeFieldClosure p)
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n), hψ]
        exact evalX.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (CoordinateFamily.map (liftHom : _ →+* S) x₀ l) := by
    refine truncate_eq_iff_coeff_eq.2 fun j hj => ?_
    have huni : (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [wittVariables, hj]
    change _ = liftHom (i₀ ((wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_X_eq_coeff (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hTruncEval (P) : WittVector.truncate n
      (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (liftHom : _ →+* S) (evalParamsAndVars c₀ x₀ P)) := by
    rw [witt_map_mv_eval_algebra_map]
    exact truncate_mv_eval_congr n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (liftHom : _ →+* S) (Z₀ i)) :=
    truncate_eq_of_mul_eq_of_unit n hD (hTruncEval 𝒜.D) (hTruncEval _) ((hSecondCond i).trans
        (poly_eval_zero_eq_mv_eval_coeff_zero _ _ _))
      (by rw [← map_mul, hMulZ i])
  have hTruncBeta :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (liftHom : _ →+* S) β₀) :=
    truncate_eq_of_mul_eq_of_unit n hD (hTruncEval 𝒜.D) (hTruncEval _) (hβ.trans (poly_eval_zero_eq_mv_eval_coeff_zero _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg liftHom hE
  rw [map_mul, map_pow, ← ev_map_witt_family (fun _ : σ => n) liftHom, ← ev_map_witt_family (fun _ : ζ => n) liftHom] at e
  rw [truncate_eq_iff_coeff_eq.1 hTruncBeta 0 hn,
    ev_congr_of_coeff_eq (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun l j hj => truncate_eq_iff_coeff_eq.1 (hx (.inl l)) j hj),
    ev_congr_of_coeff_eq (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun i j hj => truncate_eq_iff_coeff_eq.1 (hZS i) j hj)]
  exact e

end ArithBounds.WittChartReduction
