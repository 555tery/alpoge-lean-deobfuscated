/- Reading edition
Shows that the square thickening is trivial when k < t and uses compatibility of zeroth
Witt coefficients with evaluation to deduce vanishing under a unit Jacobian.
-/

import P.Arithmetic.F.FilteredWittCoordinateInverseStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)

private lemma square_thickening_eq_bot_of_lt (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (hkBound7 : (k : ℝ) < t) :
    squareThickening p K n t k r = ⊥ := by
  have h : (weightAtLeast p (fun _ : κ => n) K 1 t ⊓ weightAtMost p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weightAtLeast, mem_restrictSupport_iff] at h₁
    rw [weightAtMost, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ indexWeight p 1 a := h₁ ha
    have e₂ : indexWeight p 1 a ≤ k := h₂ ha
    linarith
  rw [squareThickening, h, Submodule.map_bot]

private lemma ev_witt_eval_coeff_zero2 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) P).coeff 0) =
      (evalWittPolynomial p K x P).coeff 0 := by
  let f : JetCoeffIndex K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (evalWittPolynomial p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, wittVariables, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem eq_zero_of_lt_and_unit_jacobian : JacobianThickeningVanishing := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x hkBound7 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [square_thickening_eq_bot_of_lt p (m + 1) _ (by exact_mod_cast hkBound7), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have hIndexJ : (evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (jacobian5 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := ev_witt_eval_coeff_zero2 p m x (jacobian5 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ hIndexJ)

end ArithmeticCore.FixedDegree2
