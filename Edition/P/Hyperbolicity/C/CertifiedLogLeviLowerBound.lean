/- Reading edition
Combines compactness, projective estimates and a frame certificate to bound the Levi form
of the logarithmic quadratic weight below by a negative integer multiple of the projective
form.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.N.NormalizedPolynomialWeightRegularity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2.CertifiedLogLeviLowerBound

open ArithmeticCore.Hyperbolic2.FrameWeightRestriction ArithmeticCore.Hyperbolic2.PolynomialWeightRegularity

variable {N n : ℕ}

theorem exists_log_levi_lower_bound (hGram10 : GramExistenceAndDeterminantChange) (hIdempotence2 : ConeGeometry3) (hInitialBase : LogHermitianFormLeviLowerBound) {C : MetricCone3 N n} {δ : ℝ}
    {φ : ComplexVec N → ℝ} {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ h) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → ComplexVec N) (η : ℂ → ComplexVec C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.periodPoints2 →
        -(β : ℝ) * projectiveMetricSq (X z) (deriv X z) ≤ leviForm2 (fun t => Real.log (realQuadraticForm (normalizedWeightMatrix h (X t)) (η t))) z 1 := by
  set K : Set (ComplexVec N) := {y ∈ C.periodPoints2 | normSq2 y = 1} with hKDef
  have hK : IsCompact K := (hIdempotence2 N n C.toCone).1
  have h0 : (0 : ComplexVec N) ∉ K := fun h => h.1.1 rfl
  have hPD : ∀ y ∈ K, (Matrix.of ((fun y : ComplexVec N => fun i j => normalizedWeightMatrix h y i j) y)).PosDef := by
    intro y hy
    have hy' := (hc y hy.1 hy.2).1
    have he : Matrix.of ((fun y : ComplexVec N => fun i j => normalizedWeightMatrix h y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j) := by
      rw [← weight_matrix_of_sq_norm_eq_one h hy.2]
      rfl
    rw [he]
    exact hy'
  have hScale9 : ∀ (a : ℂ) (y : ComplexVec N), a ≠ 0 →
      (fun y : ComplexVec N => fun i j => normalizedWeightMatrix h y i j) (a • y) = (fun y : ComplexVec N => fun i j => normalizedWeightMatrix h y i j) y := by
    intro a y ha
    simp only [weight_matrix_smul h ha y]
  obtain ⟨b, hb, hB⟩ := hInitialBase N C.R (fun y => fun i j => normalizedWeightMatrix h y i j) K (contDiffOn_weight_matrix h) hScale9 hK h0 hPD
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη hEta10 hXNe => ?_⟩
  refine le_trans (b := -b * projectiveMetricSq (X z) (deriv X z)) ?_ ?_
  · have hf : 0 ≤ projectiveMetricSq (X z) (deriv X z) := (((hGram10 N 0).2 (X z) hXNe.1).2 (deriv X z)).2.1
    have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
    nlinarith
  have hpos : 0 < normSq2 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hXNe.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (normSq2 (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((hIdempotence2 N n C.toCone).2.2 (X z) hXNe).1 a ha0 |>.1, ?_⟩
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη hEta10 ⟨a, hmem⟩

end ArithmeticCore.Hyperbolic2.Log2.CertifiedLogLeviLowerBound
