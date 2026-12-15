/- Reading edition
Uses the idempotence assumption, a frame certificate, and a Gaussian witness to show that
the restricted coordinate matrix sends nonzero vectors to nonzero vectors throughout the
closed unit disk.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.RestrictedFrameNonvanishing

open FrameWeightRestriction

variable {N n : ℕ}

theorem eval_smul_of_isHomogeneous {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (a : ℂ)
    (y : ComplexVec N) : MvPolynomial.eval (a • y) P = a ^ e * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

theorem restrict_coordinates_mul_vec_ne_zero (hIdempotence : ConeGeometry3) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {R e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.isFrameCertificate δ φ e σ c) {T : ℝ} {X : ℂ → ComplexVec N} {B : ℂ → Fin n → ComplexVec N}
    {L : ℂ → Fin (n + 1) → ComplexVec N} (hX : C.IsBoundedDualFrame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {w : Fin n → ℂ} (hw : w ≠ 0) : (evalPairingMatrix σ L X z).mulVec w ≠ 0 := by
  intro h0
  apply hw
  have hframe := (hX.1 z hz).1
  have hDual := (hX.1 z hz).2
  have hy : X z ∈ C.periodPoints2 := hframe.1
  have hpos : 0 < normSq2 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (normSq2 (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hScale9 := ((hIdempotence N n C.toCone).2.2 (X z) hy).1 a ha0
  have hnorm : normSq2 (a • X z) = 1 := by
    simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have hSmooth := hc.2 (a • X z) hScale9.1 hnorm
  set ℓ : ComplexVec N := ∑ b, w b • L z b.succ with hℓ
  have hDot : ∀ v : ComplexVec N, ℓ ⬝ᵥ v = ∑ b, w b * (L z b.succ ⬝ᵥ v) := by
    intro v
    simp only [hℓ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  have hσ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (a • X z) (σ i l)) = 0 := by
    intro i
    have hFourK : (fun l => MvPolynomial.eval (a • X z) (σ i l)) = a ^ e • fun l => MvPolynomial.eval (X z) (σ i l) :=
      funext fun l => eval_smul_of_isHomogeneous (hc.1 i l) a (X z)
    rw [hFourK, dotProduct_smul, hDot]
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, evalPairingMatrix, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [dotProduct, smul_eq_mul]
    rw [show (∑ b, w b * ∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) =
      ∑ b, (∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) * w b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, hi, mul_zero]
  let f : ComplexVec N →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun u v => dotProduct_add ℓ u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  have hKer : ∀ V, C.IsTangent2 (a • X z) V → ℓ ⬝ᵥ V = 0 := by
    intro V hV
    have hmem := hSmooth.2.1 V hV
    have hle : Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (a • X z) (σ i l)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v ⟨i, hi⟩ => by
        rw [← hi]
        exact hσ i
    exact hle hmem
  funext b
  have hB : C.IsTangent2 (X z) (B z b) := by
    have := hframe.2.1 b.succ
    simpa using this
  have h1 := hKer (B z b) (hScale9.2 _ hB)
  rw [hDot] at h1
  rw [Finset.sum_eq_single b] at h1
  · have hCoeff18 := hDual b.succ b.succ
    simp only [Fin.cons_succ, ite_true] at hCoeff18
    rw [hCoeff18, mul_one] at h1
    exact h1
  · intro b' _ hb'
    have hCoeff18 := hDual b'.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj, hb', ite_false] at hCoeff18
    rw [hCoeff18, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end ArithmeticCore.Hyperbolic2.RestrictedFrameNonvanishing
