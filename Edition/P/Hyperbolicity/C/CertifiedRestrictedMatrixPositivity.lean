/- Reading edition
Extends tangency of certified homogeneous polynomial fields from normalized cone points to
all cone points and proves positive definiteness of the restricted matrix along bounded
discs.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity
import P.Hyperbolicity.R.RestrictedFrameNonvanishing

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.CertifiedRestrictedMatrixPositivity

open FrameWeightRestriction

variable {N n R : ℕ}

private theorem normSq_smul5 (a : ℂ) (y : ComplexVec N) : normSq2 (a • y) = ‖a‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem normSq_pos12 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem exists_normalizing_scalar2 {y : ComplexVec N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ normSq2 (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := normSq_pos12 hy
  refine ⟨Real.sqrt (normSq2 y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [normSq_smul5, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem certified_fields_tangent {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hIdempotence : ConeGeometry3) (hc : C.isFrameCertificate δ φ e σ c) :
    ∀ y ∈ C.periodPoints2, ∀ i, C.IsTangent2 y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, hBall6⟩ := exists_normalizing_scalar2 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.periodPoints2 := (((hIdempotence N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu hBall6).1 i
  have hrSq : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hScaledY := (((hIdempotence N n C.toCone).2.2 _ hu).1 _ hrSq).2 _ htu
  have hY2 : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hY2] at hScaledY
  intro j
  have h := hScaledY j
  simp only [RestrictedFrameNonvanishing.eval_smul_of_isHomogeneous (hc.1 i _)] at h
  have hPowBound8 : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (evalGradient (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left hPowBound8

theorem restricted_weight_matrix_posDef (hIdempotence : ConeGeometry3) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.isFrameCertificate δ φ e σ c) {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsBoundedDualFrame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (restrictedWeightMatrix σ c L X z)).PosDef := by
  have hy : X z ∈ C.periodPoints2 := (hX.1 z hz).1.1
  obtain ⟨r, hr, hBall6⟩ := exists_normalizing_scalar2 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.periodPoints2 := (((hIdempotence N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu hBall6).2.2.1
  have hMemA : normalizedWeightMatrix c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← PolynomialWeightRegularity.weight_matrix_smul c hr0 (X z), PolynomialWeightRegularity.weight_matrix_of_sq_norm_eq_one c hBall6]
  have hinj : Function.Injective (evalPairingMatrix σ L X z).mulVec := by
    intro w w' h
    by_contra hNonzero
    exact RestrictedFrameNonvanishing.restrict_coordinates_mul_vec_ne_zero hIdempotence hc hX hz (sub_ne_zero.mpr hNonzero)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (hMemA ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end ArithmeticCore.Hyperbolic2.CertifiedRestrictedMatrixPositivity
