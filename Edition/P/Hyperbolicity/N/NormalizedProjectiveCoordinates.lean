/- Reading edition
Defines bounded scale-invariant real coordinates from normalized complex products and
constructs linear combinations realizing prescribed real differentials orthogonal to the
base vector.
-/

import P.Hyperbolicity.C.ConeDiscVariationConditions

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.ProjectiveCoordinates

variable {N : ℕ}

noncomputable def projectiveCoordinate3 (i : Fin N × Fin N × Bool) (y : ComplexVec N) : ℝ :=
  (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re / normSq2 y

private theorem sum_norm_sq_smul8 (c : ℂ) (y : ComplexVec N) : normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  simp [normSq2, Finset.mul_sum, mul_pow]

private theorem sum_norm_sq_pos4 {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have h1 : 0 < ‖y j‖ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private theorem norm_apply_sq_le_sum_norm_sq2 (y : ComplexVec N) (k : Fin N) : ‖y k‖ ^ 2 ≤ normSq2 y :=
  Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ k)

private theorem cont_diff_sum_norm_sq7 : ContDiff ℝ ∞ (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem contDiff_coordinate_numerator (i : Fin N × Fin N × Bool) :
    ContDiff ℝ ∞ (fun y : ComplexVec N => (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : ComplexVec N => starRingEnd ℂ (y i.1)) :=
    Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i.1)
  exact Complex.reCLM.contDiff.comp ((h1.mul contDiff_const).mul (contDiff_apply ℝ ℂ i.2.1))

theorem projective_coordinate_scale_smooth (i : Fin N × Fin N × Bool) : isScaleInvariantSmooth (projectiveCoordinate3 i) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    exact ((contDiff_coordinate_numerator i).contDiffAt.div (f := fun y : ComplexVec N => _) cont_diff_sum_norm_sq7.contDiffAt
      (sum_norm_sq_pos4 (by simpa using hy)).ne').contDiffWithinAt
  · unfold projectiveCoordinate3
    rw [sum_norm_sq_smul8]
    have hcBound3 : (‖c‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have : (starRingEnd ℂ ((c • y) i.1) * (if i.2.2 then I else 1) * (c • y) i.2.1) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y i.1) * (if i.2.2 then I else 1) * y i.2.1) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.re_ofReal_mul, mul_div_mul_left _ _ hcBound3]

theorem abs_projective_coordinate_le_one (i : Fin N × Fin N × Bool) (y : ComplexVec N) : |projectiveCoordinate3 i y| ≤ 1 := by
  unfold projectiveCoordinate3
  rcases eq_or_ne y 0 with rfl | hy
  · simp [normSq2]
  have hp := sum_norm_sq_pos4 hy
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hc : ‖(if i.2.2 then I else 1 : ℂ)‖ = 1 := by split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_conj]
  have h1 := norm_apply_sq_le_sum_norm_sq2 y i.1
  have h2 := norm_apply_sq_le_sum_norm_sq2 y i.2.1
  nlinarith [sq_nonneg (‖y i.1‖ - ‖y i.2.1‖), norm_nonneg (y i.1), norm_nonneg (y i.2.1)]

theorem sum_diagonal_coordinates_eq_one (y : ComplexVec N) (hy : y ≠ 0) : ∑ k, projectiveCoordinate3 (k, k, false) y = 1 := by
  unfold projectiveCoordinate3
  rw [← Finset.sum_div, div_eq_one_iff_eq (sum_norm_sq_pos4 hy).ne']
  unfold normSq2
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem real_imag_mul_recombine (z u v : ℂ) :
    z.re * (u * 1 * v).re + z.im * (u * I * v).re = (z * (u * v)).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem sum_coordinates_eq_dot_ratio (x w y : ComplexVec N) :
    ∑ i : Fin N × Fin N × Bool, (if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
        else (x i.1 * starRingEnd ℂ (w i.2.1)).re) * projectiveCoordinate3 i y =
      (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / normSq2 y := by
  unfold projectiveCoordinate3
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  simp_rw [add_comm ((x _ * _).im * _), real_imag_mul_recombine]
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
    Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

theorem exists_coordinate_sum_with_fderiv (x w : ComplexVec N) (hx : x ≠ 0) (hw : star w ⬝ᵥ x = 0) :
    ∃ p : Fin N × Fin N × Bool → ℝ, ∑ i, p i * projectiveCoordinate3 i x = 0 ∧
      ∀ V, fderiv ℝ (fun y => ∑ i, p i * projectiveCoordinate3 i y) x V = (star w ⬝ᵥ V).re := by
  refine ⟨fun i => if i.2.2 then (x i.1 * starRingEnd ℂ (w i.2.1)).im
    else (x i.1 * starRingEnd ℂ (w i.2.1)).re, ?_, ?_⟩
  · rw [sum_coordinates_eq_dot_ratio, hw]
    simp
  intro V
  simp_rw [sum_coordinates_eq_dot_ratio]
  let A : ComplexVec N →L[ℝ] ℂ := ∑ k, star x k • (ContinuousLinearMap.proj k : ComplexVec N →L[ℝ] ℂ)
  let B : ComplexVec N →L[ℝ] ℂ := ∑ k, star w k • (ContinuousLinearMap.proj k : ComplexVec N →L[ℝ] ℂ)
  have hA : ∀ y, A y = star x ⬝ᵥ y := fun y => by
    simp [A, dotProduct]
  have hB : ∀ y, B y = star w ⬝ᵥ y := fun y => by
    simp [B, dotProduct]
  have hp := sum_norm_sq_pos4 hx
  have hconj : HasFDerivAt (fun y => starRingEnd ℂ (A y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp A).hasFDerivAt
  have hProdBound := hconj.mul B.hasFDerivAt
  have hnum := Complex.reCLM.hasFDerivAt.comp x hProdBound
  have hinv : DifferentiableAt ℝ (fun y => (normSq2 y)⁻¹) x :=
    ((cont_diff_sum_norm_sq7.contDiffAt (x := x)).inv hp.ne').differentiableAt (by simp)
  have hDegree := hnum.mul hinv.hasFDerivAt
  have hFun : (fun y => (starRingEnd ℂ (star x ⬝ᵥ y) * (star w ⬝ᵥ y)).re / normSq2 y) =
      (⇑Complex.reCLM ∘ ((fun y => starRingEnd ℂ (A y)) * ⇑B)) * fun y => (normSq2 y)⁻¹ := by
    funext y
    simp [hA, hB, div_eq_mul_inv]
  rw [hFun, hDegree.fderiv]
  have hxx : starRingEnd ℂ (star x ⬝ᵥ x) = (normSq2 x : ℂ) := by
    simp only [dotProduct, normSq2, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj,
      Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.conj_mul']
  simp [hA, hB, hw, hxx]
  field_simp

theorem exists_dot_eq_of_linearIndependent {m : ℕ} (v : Fin m → ComplexVec N) (hWitness : LinearIndependent ℂ v) (z : Fin m → ℂ) :
    ∃ u : ComplexVec N, ∀ a, u ⬝ᵥ v a = z a := by
  have hr : (Matrix.of v).rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hAction4 : (Matrix.of v).row = v := rfl
    rw [hAction4, finrank_span_eq_card hWitness, Fintype.card_fin]
  have htop : LinearMap.range (Matrix.of v).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : z ∈ LinearMap.range (Matrix.of v).mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨u, fun a => ?_⟩
  rw [← hu, Matrix.mulVecLin_apply, dotProduct_comm]
  rfl

end ArithmeticCore.Hyperbolic2.ProjectiveCoordinates
