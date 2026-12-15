/- Reading edition
Shows Witt-vector relation coordinates vanish at integer solutions and weight-at-least-one
polynomials vanish under zero substitutions, proving relation ideal vanishing.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents
public import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem ev_witt_coeff_eq_zero_of_eval_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (integerWittPoint p K z) ((aeval (wittVariables p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : CoordPolynomial K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (integerWittPoint p K z)).toRingHom with hφ
  set T : WittVector p (CoordPolynomial K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (wittVariables p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (integerWittPoint p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, wittVariables,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (wittVariables p (fun _ : ι => n) K) ρ) = 0 := by
    rw [FiltrationTransfer.map_aeval_int, funext huni, ← FiltrationTransfer.map_aeval_int,
        FiltrationTransfer.aeval_integerWittPoint, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem map_aeval_eq_zero_of_weight_ge_one {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : CoordIndex dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : CoordPolynomial K dep) (hQ : Q ∈ weightAtLeast p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : WittMultiIndex dep) ∈ (Q.support : Set (WittMultiIndex dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, indexWeight, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem relation_ideal_vanishes : RelationIdealVanishes := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar R =>
      n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) with hφ
  have h0 : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact map_aeval_eq_zero_of_weight_ge_one φ _
      (fun v => ev_witt_coeff_eq_zero_of_eval_zero z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) *
      weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end ArithmeticCore.Roth2
