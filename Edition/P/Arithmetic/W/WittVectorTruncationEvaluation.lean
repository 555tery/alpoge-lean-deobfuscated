/- Reading edition
Studies truncations of Witt vectors under polynomial evaluation, maps and universal
coordinate points, giving a generic-point criterion for vanishing over algebraically
closed fields of characteristic p.
-/

import P.Vojta.C.ClearedPeriodRepresentationIdentities
import P.Vojta.T.TeichmullerClearingAndRootSummation
import P.Vojta.W.WittFiltrationAndScaledRootExpansions
import P.Vojta.W.WittRootSplittingAndChartEstimates
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V

def appendFamily2 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : CoordinateFamily p ι S) (Z : φ → CoordinateFamily p ζ S)
    (β : φ → WittVector p S) : CoordinateFamily p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_iff_coeff_eq5 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem map_evalParamsVars5 {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (evalParamsVars c x P) =
      evalParamsVars (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (evalParamsVars c x) =
      evalParamsVars (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalParamsVars]
    · intro v
      cases v <;> simp [evalParamsVars]
  exact RingHom.congr_fun h P

private theorem truncate_evalParamsVars_congr {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evalParamsVars c x P) = WittVector.truncate n (evalParamsVars c x' P) := by
  have e : (WittVector.truncate n).comp (evalParamsVars c x) =
      (WittVector.truncate n).comp (evalParamsVars c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalParamsVars]
    · intro v
      cases v <;> simp [evalParamsVars, h]
  exact RingHom.congr_fun e P

private theorem truncate_eq_of_mul_eq {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hTruncateDEq : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hTruncateDEq]

private theorem map_map_algebraMap_witt {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem map_evalParamsVars_algebraMap {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (evalParamsVars (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      evalParamsVars (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [map_evalParamsVars5]
  simp only [map_map_algebraMap_witt]

private theorem evalCoeffPoly_zero {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalCoeffPoly c x 0 a = evalParamsVars c x (a.coeff 0) := by
  rw [evalCoeffPoly, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem ev_congr_of_coeff_eq4 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : CoordinateFamily p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : CoordPolynomial K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_map3 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : CoordinateFamily p ι B) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, CoordinateFamily.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ev_X {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : CoordinateFamily p ι S) (v : CoordIndex dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem ev_wittVariables2 {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep K) Q = Q := by
  have h : (fun v : CoordIndex dep => (wittVariables p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [wittVariables, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_evalParamsVars_eq {γ ι : Type} (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    {S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x : _ →+* S)
        (evalParamsVars
          (fun g => WittVector.map
            (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)) (c g))
          (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) P)) := by
  rw [map_evalParamsVars_algebraMap]
  apply truncate_evalParamsVars_congr
  intro l
  rw [truncate_eq_iff_coeff_eq5]
  intro j hj
  simp only [wittVariables, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (ev_X (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem map_appendFamily {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : CoordinateFamily p ι A) (Z : φ → CoordinateFamily p ζ A) (β : φ → WittVector p A) :
    CoordinateFamily.map g (appendFamily2 x Z β) =
      appendFamily2 (CoordinateFamily.map g x) (fun f => CoordinateFamily.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem truncated_solution_transfer {γ σ ν ζ φ : Type} (ℬ : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S),
      (evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω)
      (x₀ : CoordinateFamily p (σ ⊕ ν) Ω) (Z₀ : φ → CoordinateFamily p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        evalCoeffPoly (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        evalCoeffPoly (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (appendFamily2 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
          (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → CoordinateFamily p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
          (evalParamsVars c' x ℬ.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ ℬ.W = 0 →
          (∀ f i, evalParamsVars c' x ℬ.D * Z f i = evalCoeffPoly c' x Θ (ℬ.z f i)) →
          (∀ f, evalParamsVars c' x ℬ.D * β f = evalCoeffPoly c' x Θ (ℬ.β f)) →
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (appendFamily2 x Z β) G = 0 := by
  classical
  obtain ⟨witnessD, hdU⟩ : ∃ d : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n),
      (evalParamsVars
        (fun g => WittVector.map
          (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)) (c g))
        (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S),
      (evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x ℬ.D).coeff 0 =
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x witnessD := by
    intro S _ _ x
    rw [truncate_eq_iff_coeff_eq5.1 (truncate_evalParamsVars_eq n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : witnessD = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have hPowersLe := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away witnessD) := IsLocalization.isDomain_localization hPowersLe
  have : CharP (Localization.Away witnessD) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)).injective p
  let i₀ := IsScalarTower.toAlgHom (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n)
    (Localization.Away witnessD)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away witnessD) hPowersLe
  let x₀ : CoordinateFamily p (σ ⊕ ν) (Localization.Away witnessD) :=
    CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p))
  let c₀ := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD)) (c g)
  have hCoeffZero2 : (evalParamsVars c₀ x₀ ℬ.D).coeff 0 = i₀ witnessD := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (map_evalParamsVars_algebraMap i₀ c (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ witnessD) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away witnessD) witnessD
  let u := WittVector.mkUnit (a := hu.unit) (A := evalParamsVars c₀ x₀ ℬ.D)
    (by rw [hCoeffZero2, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away witnessD)) = evalParamsVars c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → CoordinateFamily p ζ (Localization.Away witnessD) := fun f i =>
    ↑u⁻¹ * evalParamsVars c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away witnessD) := fun f =>
    ↑u⁻¹ * evalParamsVars c₀ x₀ ((ℬ.β f).coeff 0)
  have hEvalMul : ∀ f i, evalParamsVars c₀ x₀ ℬ.D * Z₀ f i = evalParamsVars c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, evalParamsVars c₀ x₀ ℬ.D * β₀ f = evalParamsVars c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away witnessD))
  let ι₀ : Localization.Away witnessD →+* Ω₀ := (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).comp
    (algebraMap (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  have hInjective : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away witnessD)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away witnessD) (FractionRing (Localization.Away witnessD)))
  let alg : Algebra (PrimeCoordinates.PrimeFieldClosure p) Ω₀ :=
    (ι₀.comp (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD))).toAlgebra
  let j₀ : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hJInj : Function.Injective j₀ := hInjective
  have hEvalMap2 : ∀ P, evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω₀) (c g))
      (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (evalParamsVars c₀ x₀ P) :=
    fun P => (map_evalParamsVars_algebraMap j₀ c x₀ P).symm
  have hEvalMap : ∀ Q, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) (CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [ev_map3]
    change j₀ (ev _ _ (CoordinateFamily.map (i₀ : _ →+* _) (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p))) Q) = _
    rw [ev_map3, ev_wittVariables2]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, CoordinateFamily.map (j₀ : _ →+* Ω₀) x₀,
    fun f => CoordinateFamily.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (hJInj ((hEvalMap a).symm.trans (hab.trans (hEvalMap b))))
  · rw [hEvalMap2, WittVector.map_coeff, hCoeffZero2]
    intro h
    exact hu.ne_zero (hJInj (h.trans (map_zero j₀).symm))
  · intro f i
    rw [evalCoeffPoly_zero, hEvalMap2, hEvalMap2, ← hEvalMul f i, map_mul]
    rfl
  · intro f
    rw [evalCoeffPoly_zero, hEvalMap2, hEvalMap2, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (PrimeCoordinates.PrimeFieldClosure p) _ (appendFamily2 x₀ Z₀ β₀) G = 0 := by
    apply hJInj
    rw [map_zero, ← ev_map3, map_appendFamily]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD hRootsSpec hAuxRoot hβ
  have hΘ : Θ = 0 := by rwa [hW, evalCoeffPoly, Polynomial.eval₂_X] at hRootsSpec
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  let evalX := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x
  have hφ : evalX witnessD ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away witnessD →+* S :=
    IsLocalization.lift (M := Submonoid.powers witnessD) (g := (evalX : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away witnessD) a) = evalX a := fun a =>
    IsLocalization.lift_eq _ a
  have hPsiCommutes : ∀ r, ψ (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (Localization.Away witnessD) r) =
      algebraMap (PrimeCoordinates.PrimeFieldClosure p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n),
      hψ]
    exact evalX.commutes r
  let localizationMap : Localization.Away witnessD →ₐ[PrimeCoordinates.PrimeFieldClosure p] S := { ψ with commutes' := hPsiCommutes }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (CoordinateFamily.map (localizationMap : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_iff_coeff_eq5]
    intro j hj
    have hu : (wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [wittVariables, hj]
    change _ = localizationMap (i₀ ((wittVariables p (fun _ : σ ⊕ ν => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_X (K := PrimeCoordinates.PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hEvalMapS : ∀ P, evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g))
      (CoordinateFamily.map (localizationMap : _ →+* S) x₀) P = WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ P) :=
    fun P => (map_evalParamsVars_algebraMap localizationMap c x₀ P).symm
  have hTruncEval : ∀ P, WittVector.truncate n
      (evalParamsVars (fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ P)) := by
    intro P
    rw [← hEvalMapS]
    exact truncate_evalParamsVars_congr n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ ℬ.D) *
        WittVector.map (localizationMap : _ →+* S) (Z₀ f i) =
        WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, hEvalMul f i]
    exact truncate_eq_of_mul_eq n hD (hTruncEval ℬ.D) (hTruncEval _) ((hAuxRoot f i).trans (evalCoeffPoly_zero _ _ _)) h'
  have hTruncateBeta : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (localizationMap : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ ℬ.D) *
        WittVector.map (localizationMap : _ →+* S) (β₀ f) =
        WittVector.map (localizationMap : _ →+* S) (evalParamsVars c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact truncate_eq_of_mul_eq n hD (hTruncEval ℬ.D) (hTruncEval _) ((hβ f).trans (evalCoeffPoly_zero _ _ _)) h'
  have e := congrArg localizationMap hE
  rw [map_zero, ← ev_map3, map_appendFamily] at e
  rw [← e]
  refine ev_congr_of_coeff_eq4 (K := PrimeCoordinates.PrimeFieldClosure p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact truncate_eq_iff_coeff_eq5.1 (hx l) j hj
  · exact truncate_eq_iff_coeff_eq5.1 (hZS f i) j hj
  · exact truncate_eq_iff_coeff_eq5.1 (hTruncateBeta f) j hj

end ArithmeticCore.GridBoundary
