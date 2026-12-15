/- Reading edition
Shows that the reflected coefficient operator is linear and commutes with multiplication
by Frobenius coefficient polynomials using congruences modulo Xᵖ.
-/

module

public import P.Arithmetic.W.WittSeriesShiftAndReflection

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

namespace PolynomialShiftData
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : PolynomialShiftData ι κ c p)
  (K : Type) [Field K]

omit [Fintype ι] [Fact p.Prime] in
private theorem reflected_sum_mul_add_pow (d r : JetCoeffIndex K 2 ι) (Q q : Polynomial (Polynomial (JetCoeffIndex K 2 ι))) :
    ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p)
      ((algebraMap _ (Polynomial (Polynomial _)) r * Q + Polynomial.X ^ p * q).coeff j)) =
      r * ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p) (Q.coeff j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : ¬p ≤ j := not_le.2 (Finset.mem_range.1 hj)
  simp [Polynomial.coeff_X_pow_mul', hj, Polynomial.algebraMap_apply, Polynomial.reflect_C_mul]

omit [Fact p.Prime] in
private theorem ev_witt_variables_coeff_zero3 {L A : Type} [CommRing A] [Algebra K A] (z : CoordinateFamily p L A) (l : L) :
    ev K _ z ((wittVariables p (fun _ : L => 2) K l).coeff 0) = (z l).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  exact aeval_X _ _

private theorem X_dvd_substituted_correction (l : ι) :
    Polynomial.X ∣ ev K _ (S.seriesSubstitution K) ((wittEvalPoly p K (S.η l)).coeff 0) := by
  have hη : S.η l ∈ Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) := by
    refine mem_ideal_span_X_image.2 fun m hm => ?_
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (S.support l m hm).1)
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  let φ : MvPolynomial (ι ⊕ Option κ) ℤ →+* Polynomial (Polynomial (JetCoeffIndex K 2 ι)) :=
    (ev K (fun _ : ι ⊕ Option κ => 2) (S.seriesSubstitution K)).toRingHom.comp
      (WittVector.constantCoeff.comp (aeval (wittVariables p (fun _ : ι ⊕ Option κ => 2) K)).toRingHom)
  have hle : Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) ≤ Ideal.comap φ (Ideal.span {Polynomial.X}) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.mem_span_singleton.2 ⟨Polynomial.C (Polynomial.C
      ((wittEvalPoly p K (S.ρ i)).coeff 0)), ?_⟩
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      WittVector.constantCoeff_apply, ev_witt_variables_coeff_zero3]
    dsimp only [seriesSubstitution]
    rw [WittVector.teichmuller_coeff_zero]
  exact Ideal.mem_span_singleton.1 (hle hη)

private theorem eval_shifted_witt_coeff_zero (l : ι) :
    ev K _ (S.seriesSubstitution K) (S.shift K ((wittVariables p (fun _ : ι => 2) K l).coeff 0)) =
      algebraMap _ _ ((wittVariables p (fun _ : ι => 2) K l).coeff 0) +
        ev K _ (S.seriesSubstitution K) ((wittEvalPoly p K (S.η l)).coeff 0) := by
  rw [shift, ev_witt_variables_coeff_zero3, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
    map_add, ev_witt_variables_coeff_zero3]
  simp [seriesSubstitution, Polynomial.algebraMap_apply, WittVector.map_coeff]

private theorem shifted_frobenius_mod_X_pow [CharP K p] (h : MvPolynomial ι ℤ) :
    ∃ q, ev K _ (S.seriesSubstitution K) (S.shift K (wittEvalZeroPow p K h)) =
      algebraMap _ _ (wittEvalZeroPow p K h) + Polynomial.X ^ p * q := by
  set I : Ideal (Polynomial (Polynomial (JetCoeffIndex K 2 ι))) := Ideal.span {Polynomial.X}
  let Φ : JetCoeffIndex K 2 ι →+* Polynomial (Polynomial (JetCoeffIndex K 2 ι)) :=
    ((ev K _ (S.seriesSubstitution K)).comp (S.shift K)).toRingHom
  let Ψ : JetCoeffIndex K 2 ι →+* Polynomial (Polynomial (JetCoeffIndex K 2 ι)) := algebraMap _ _
  have key : ((Ideal.Quotient.mk I).comp Φ).comp (aeval (R := ℤ) fun l =>
      (wittVariables p (fun _ : ι => 2) K l).coeff 0).toRingHom =
      ((Ideal.Quotient.mk I).comp Ψ).comp (aeval (R := ℤ) fun l =>
        (wittVariables p (fun _ : ι => 2) K l).coeff 0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun l => ?_
    obtain ⟨e, he⟩ := S.X_dvd_substituted_correction K l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Ideal.Quotient.eq]
    change ev K _ (S.seriesSubstitution K) (S.shift K _) - algebraMap _ _ _ ∈ I
    rw [eval_shifted_witt_coeff_zero, he, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (· h) key))
  refine ⟨r ^ p, ?_⟩
  have hb : wittEvalZeroPow p K h = aeval (fun l => (wittVariables p (fun _ : ι => 2) K l).coeff 0) h ^ p := by
    rw [wittEvalZeroPow, wittEvalPoly]
    congr 1
    change (WittVector.constantCoeff (p := p) (R := JetCoeffIndex K 2 ι)).toIntAlgHom (aeval _ h) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hr' := sub_eq_iff_eq_add'.1 hr
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr'
  change Φ (wittEvalZeroPow p K h) = Ψ (wittEvalZeroPow p K h) + _
  rw [hb, map_pow, map_pow, hr', add_pow_char, mul_pow]

end PolynomialShiftData

open PolynomialShiftData in
theorem reflection_linearity : ReflectionLinearity := by
  intro ι κ _ _ c p _ S K _ _
  refine ⟨⟨fun A B => ?_, fun a A => ?_⟩, fun h A => ?_⟩
  · simp [clearedShiftSum, Polynomial.reflect_add, Finset.sum_add_distrib]
  · have ha := reflected_sum_mul_add_pow (p := p) K ((wittEvalPoly p K S.Δ).coeff 0) (algebraMap K _ a)
      (ev K _ (S.seriesSubstitution K) (S.shift K A)) 0
    rw [mul_zero, add_zero, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      ← Algebra.smul_def] at ha
    simpa [clearedShiftSum] using ha
  · obtain ⟨q, hq⟩ := S.shifted_frobenius_mod_X_pow K h
    rw [clearedShiftSum, map_mul, map_mul, hq, add_mul, mul_assoc, reflected_sum_mul_add_pow, clearedShiftSum]

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
