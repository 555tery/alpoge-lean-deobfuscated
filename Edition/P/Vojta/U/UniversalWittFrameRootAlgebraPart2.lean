/- Reading edition
Constructs a universal Witt frame over a localized root algebra, proves uniqueness of
simple Witt roots with prescribed constant coefficient, and establishes specialization
maps.
-/

module
public import P.Vojta.W.WeightedWittEvaluationAndRootReduction
public import P.Vojta.W.WittVectorHenselLifting

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem iterate_verschiebung_mul2 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem coeff_zero_iterate_frobenius6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eq_zero_of_mul_eq_zero_of_unit_coeff_zero3 [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, iterate_verschiebung_mul2]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius6, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem witt_root_unique_of_unit_derivative2 [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_unit_coeff_zero3 hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem is_unit_of_is_unit_coeff_zero3 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)
  (c : γ → WittVector p (PrimeFieldClosure p))

abbrev WittVariableRing (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (PrimeFieldClosure p)

def residueParams : γ → WittVariableRing p s := fun g => C ((c g).coeff 0)

def residueVars (p s : ℕ) [Fact p.Prime] : Fin s → WittVariableRing p s := fun i => X (i, 0)

def residueDenominator : WittVariableRing p s := evaluationHom2 (residueParams (s := s) c) (residueVars p s) 𝓜.dl

abbrev LocalizedWittVariableRing : Type := Localization.Away (residueDenominator 𝓜 c)

def localizedModelPolynomial : Polynomial (LocalizedWittVariableRing 𝓜 c) :=
  𝓜.W.map ((algebraMap (WittVariableRing p s) (LocalizedWittVariableRing 𝓜 c)).comp (evaluationHom2 (residueParams c) (residueVars p s)))

abbrev UniversalRootRing : Type := AdjoinRoot (localizedModelPolynomial 𝓜 c)

def toUniversalRootRing2 : WittVariableRing p s →+* UniversalRootRing 𝓜 c :=
  (AdjoinRoot.of (localizedModelPolynomial 𝓜 c)).comp (algebraMap (WittVariableRing p s) (LocalizedWittVariableRing 𝓜 c))

def liftedParams : γ → WittVector p (UniversalRootRing 𝓜 c) :=
  fun g => WittVector.map (algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c)) (c g)

def universalWittVars : Fin s → WittVector p (UniversalRootRing 𝓜 c) :=
  fun i => WittVector.mk p fun j => toUniversalRootRing2 𝓜 c (X (i, j))

theorem to_universal_root_ring_C (k : PrimeFieldClosure p) : toUniversalRootRing2 𝓜 c (C k) = algebraMap (PrimeFieldClosure p) (UniversalRootRing 𝓜 c) k := rfl

theorem eval_localized_poly_eq_eval_coeff_poly {S : Type} [CommRing S] (μ : LocalizedWittVariableRing 𝓜 c →+* S) (x : S) :
    (localizedModelPolynomial 𝓜 c).eval₂ μ x =
      evalCoeffPoly ((μ.comp (algebraMap (WittVariableRing p s) (LocalizedWittVariableRing 𝓜 c))) ∘ residueParams c)
        ((μ.comp (algebraMap (WittVariableRing p s) (LocalizedWittVariableRing 𝓜 c))) ∘ residueVars p s) x 𝓜.W := by
  unfold localizedModelPolynomial evalCoeffPoly
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_params_vars2]

theorem eval_coeff_poly_at_universal_root :
    evalCoeffPoly (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s)
      (AdjoinRoot.root (localizedModelPolynomial 𝓜 c)) 𝓜.W = 0 := by
  have := eval_localized_poly_eq_eval_coeff_poly 𝓜 c (AdjoinRoot.of (localizedModelPolynomial 𝓜 c))
    (AdjoinRoot.root (localizedModelPolynomial 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem is_unit_universal_denominator : IsUnit (toUniversalRootRing2 𝓜 c (residueDenominator 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (residueDenominator 𝓜 c)).map (AdjoinRoot.of _)

theorem vanishes_on_ideal_universal_residue_params {I : Ideal (MvPolynomial γ ℤ)} (hc : VanishesOnIdeal I c) :
    VanishesOnIdeal I (toUniversalRootRing2 𝓜 c ∘ residueParams c) :=
  vanishes_on_ideal_comp4 ((toUniversalRootRing2 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem is_unit_derivative_at_universal_root {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) :
    IsUnit (evalCoeffPoly (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s)
      (AdjoinRoot.root (localizedModelPolynomial 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (evaluationHom2 (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s) 𝓜.dl) := by
    rw [← map_eval_params_vars4]; exact is_unit_universal_denominator 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalCoeffPoly (toUniversalRootRing2 𝓜 c ∘ residueParams c)
    (toUniversalRootRing2 𝓜 c ∘ residueVars p s) (AdjoinRoot.root _) (𝓜.el f)) (vanishes_on_ideal_universal_residue_params 𝓜 c hc) hd
    (eval_coeff_poly_at_universal_root 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem char_p_of_residue_closure_hom3 {A : Type} [CommRing A] [Nontrivial A] (f : PrimeFieldClosure p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem constant_coeff_comp_lifted_params :
    WittVector.constantCoeff ∘ liftedParams 𝓜 c = toUniversalRootRing2 𝓜 c ∘ residueParams c := by
  funext g; simp [liftedParams, residueParams, WittVector.map_coeff, to_universal_root_ring_C]

theorem constant_coeff_comp_universal_witt_vars :
    WittVector.constantCoeff ∘ universalWittVars 𝓜 c = toUniversalRootRing2 𝓜 c ∘ residueVars p s := by
  funext i; simp [universalWittVars, residueVars]

theorem exists_witt_point_lifting_universal_root {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) [Nontrivial (UniversalRootRing 𝓜 c)] :
    ∃ (Θ : WittVector p (UniversalRootRing 𝓜 c)) (v : Φ → WittVector p (UniversalRootRing 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (localizedModelPolynomial 𝓜 c) ∧
      IsPoint2 𝓜 (liftedParams 𝓜 c) (universalWittVars 𝓜 c) Θ v := by
  have : CharP (UniversalRootRing 𝓜 c) p := char_p_of_residue_closure_hom3 ((toUniversalRootRing2 𝓜 c).comp C)
  have hEvalZero23 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (UniversalRootRing 𝓜 c)),
      (evalCoeffPoly (liftedParams 𝓜 c) (universalWittVars 𝓜 c) θ a).coeff 0 =
        evalCoeffPoly (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s) (θ.coeff 0) a := by
    intro a θ
    have := map_eval_coeff_poly2 WittVector.constantCoeff (liftedParams 𝓜 c) (universalWittVars 𝓜 c) θ a
    rw [constant_coeff_comp_lifted_params, constant_coeff_comp_universal_witt_vars] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evaluationHom2 (liftedParams 𝓜 c) (universalWittVars 𝓜 c) f).coeff 0 =
        evaluationHom2 (toUniversalRootRing2 𝓜 c ∘ residueParams c) (toUniversalRootRing2 𝓜 c ∘ residueVars p s) f := by
    intro f
    have := map_eval_params_vars4 WittVector.constantCoeff (liftedParams 𝓜 c) (universalWittVars 𝓜 c) f
    rw [constant_coeff_comp_lifted_params, constant_coeff_comp_universal_witt_vars] at this
    exact this
  obtain ⟨Θ, hΘ, hThetaProp⟩ := WittConstruction.PolynomialRootLifting.polynomial_root_lifting p (UniversalRootRing 𝓜 c) 1
    (𝓜.W.map (evaluationHom2 (liftedParams 𝓜 c) (universalWittVars 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (localizedModelPolynomial 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := hEvalZero23 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (localizedModelPolynomial 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, eval_coeff_poly_at_universal_root] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := hEvalZero23 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (localizedModelPolynomial 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (is_unit_derivative_at_universal_root 𝓜 c hM hc))
  have hdl : IsUnit (evaluationHom2 (liftedParams 𝓜 c) (universalWittVars 𝓜 c) 𝓜.dl) := by
    apply is_unit_of_is_unit_coeff_zero3
    rw [hat, ← map_eval_params_vars4]
    exact is_unit_universal_denominator 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalCoeffPoly (liftedParams 𝓜 c) (universalWittVars 𝓜 c) Θ (𝓜.el f),
    (hThetaProp 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem exists_specialization_of_is_point {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (hCoeffBound15 : IsPoint2 𝓜 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v) :
    ∃ φ : UniversalRootRing 𝓜 c →+* S,
      (∀ q, φ (toUniversalRootRing2 𝓜 c q) = eval₂ (algebraMap (PrimeFieldClosure p) S) (fun index5 => (T index5.1).coeff index5.2) q) ∧
        φ (AdjoinRoot.root (localizedModelPolynomial 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
  let β₀ : WittVariableRing p s →+* S := eval₂Hom (algebraMap (PrimeFieldClosure p) S) fun index5 => (T index5.1).coeff index5.2
  have hBetaCompC : β₀ ∘ residueParams c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, residueParams, cS, WittVector.map_coeff]
  have hBetaCompT : β₀ ∘ residueVars p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, residueVars]
  have hBetaIsUnit : IsUnit (β₀ (residueDenominator 𝓜 c)) := by
    rw [residueDenominator, map_eval_params_vars4, hBetaCompC, hBetaCompT, ← map_eval_params_vars4]
    exact hCoeffBound15.1.map _
  let μ : LocalizedWittVariableRing 𝓜 c →+* S := IsLocalization.Away.lift (residueDenominator 𝓜 c) hBetaIsUnit
  have hμ : μ.comp (algebraMap (WittVariableRing p s) (LocalizedWittVariableRing 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hBetaIsUnit
  have hEvalZero23 : (localizedModelPolynomial 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval_localized_poly_eq_eval_coeff_poly, hμ, hBetaCompC, hBetaCompT]
    have := map_eval_coeff_poly2 WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hCoeffBound15.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) hEvalZero23, fun q => ?_, AdjoinRoot.lift_root hEvalZero23⟩
  simp only [toUniversalRootRing2, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem ev_map_algHom {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (PrimeFieldClosure p) S k) = algebraMap (PrimeFieldClosure p) S' k) (z : CoordinateFamily p ι S) (Q : CoordPolynomial (PrimeFieldClosure p) dep) :
    ev (PrimeFieldClosure p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (PrimeFieldClosure p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
