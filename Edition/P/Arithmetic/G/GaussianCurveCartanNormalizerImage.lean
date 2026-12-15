/- Reading edition
Constructs the rotation sending (x, y) to (−x, iy) on y² = x³ − x and uses its torsion
action to establish Cartan normalizer containment for primes p ≡ 3 modulo 4.
-/

module
public import P.Arithmetic.G.GaussianCurveCartanImageStatement

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults WeierstrassCurve Matrix

namespace GaussianCurveRotation

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev gaussianCurveOver (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  gaussianCurve.baseChange K

@[simp] lemma gaussianCurveOver_a1 : (gaussianCurveOver K).a₁ = 0 := by
  simp [gaussianCurveOver, gaussianCurve, WeierstrassCurve.baseChange]

@[simp] lemma gaussianCurveOver_a2 : (gaussianCurveOver K).a₂ = 0 := by
  simp [gaussianCurveOver, gaussianCurve, WeierstrassCurve.baseChange]

@[simp] lemma gaussianCurveOver_a3 : (gaussianCurveOver K).a₃ = 0 := by
  simp [gaussianCurveOver, gaussianCurve, WeierstrassCurve.baseChange]

@[simp] lemma gaussianCurveOver_a4 : (gaussianCurveOver K).a₄ = -1 := by
  simp [gaussianCurveOver, gaussianCurve, WeierstrassCurve.baseChange]

@[simp] lemma gaussianCurveOver_a6 : (gaussianCurveOver K).a₆ = 0 := by
  simp [gaussianCurveOver, gaussianCurve, WeierstrassCurve.baseChange]

lemma nonsingular_rotate {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (gaussianCurveOver K).toAffine.Nonsingular x y) :
    (gaussianCurveOver K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [gaussianCurveOver_a1, gaussianCurveOver_a2, gaussianCurveOver_a3, gaussianCurveOver_a4,
    gaussianCurveOver_a6] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def rotate2 {i : K} (hi : i ^ 2 = -1) :
    (gaussianCurveOver K).toAffine.Point → (gaussianCurveOver K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (nonsingular_rotate hi h)

lemma slope_rotate {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (gaussianCurveOver K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (gaussianCurveOver K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have hiBound3 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, gaussianCurveOver_a1, gaussianCurveOver_a2, gaussianCurveOver_a3,
    gaussianCurveOver_a4, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, hiBound3] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma rotate_add {i : K} (hi : i ^ 2 = -1) (P Q : (gaussianCurveOver K).toAffine.Point) :
    rotate2 hi (P + Q) = rotate2 hi P + rotate2 hi Q := by
  have hiBound3 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (gaussianCurveOver K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (gaussianCurveOver K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, gaussianCurveOver_a1, gaussianCurveOver_a3] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (gaussianCurveOver K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, gaussianCurveOver_a1, gaussianCurveOver_a3] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ hiBound3 (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope_rotate hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, gaussianCurveOver_a1,
      gaussianCurveOver_a2, gaussianCurveOver_a3]
    constructor
    · linear_combination (-(gaussianCurveOver K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (gaussianCurveOver K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def rotateHom {i : K} (hi : i ^ 2 = -1) :
    (gaussianCurveOver K).toAffine.Point →+ (gaussianCurveOver K).toAffine.Point :=
  AddMonoidHom.mk' (rotate2 hi) (rotate_add hi)

lemma rotate_rotate {i : K} (hi : i ^ 2 = -1) (P : (gaussianCurveOver K).toAffine.Point) :
    rotate2 hi (rotate2 hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, gaussianCurveOver_a1, gaussianCurveOver_a3]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma rotate_neg_root {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (gaussianCurveOver K).toAffine.Point) : rotate2 hi' P = -rotate2 hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, gaussianCurveOver_a1, gaussianCurveOver_a3]
    exact ⟨trivial, by ring⟩

lemma rotate_congr {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (gaussianCurveOver K).toAffine.Point) : rotate2 hi P = rotate2 hj P := by
  subst hij
  rfl

lemma galois_root_sq_neg_one {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma galois_action_rotate (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : GeometricPoints gaussianCurve) :
    galoisAction gaussianCurve σ (rotate2 hi P) =
      rotate2 (galois_root_sq_neg_one σ hi) (galoisAction gaussianCurve σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma galois_rotate_up_to_sign (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : GeometricPoints gaussianCurve,
      galoisAction gaussianCurve σ (rotate2 hi P) =
        (s : ℤ) • rotate2 hi (galoisAction gaussianCurve σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination galois_root_sq_neg_one σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [galois_action_rotate, rotate_congr _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [galois_action_rotate, rotate_congr _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      rotate_neg_root hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma map_zmod_smul_eq_val_nsmul {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma exists_torsion_basis_preimage_of_map {e : (Fin 2 → ZMod p) →+ GeometricPoints gaussianCurve}
    (he : IsTorsionBasis gaussianCurve p e)
    (f : GeometricPoints gaussianCurve →+ GeometricPoints gaussianCurve) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def torsionBasisMatrix {e : (Fin 2 → ZMod p) →+ GeometricPoints gaussianCurve}
    (he : IsTorsionBasis gaussianCurve p e)
    (f : GeometricPoints gaussianCurve →+ GeometricPoints gaussianCurve) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (exists_torsion_basis_preimage_of_map he f (Pi.single k 1)).choose

lemma torsion_matrix_apply {e : (Fin 2 → ZMod p) →+ GeometricPoints gaussianCurve}
    (he : IsTorsionBasis gaussianCurve p e)
    (f : GeometricPoints gaussianCurve →+ GeometricPoints gaussianCurve) (a : Fin 2 → ZMod p) :
    e (a ᵥ* torsionBasisMatrix he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have hIndexJ : a ᵥ* torsionBasisMatrix he f = a 0 • torsionBasisMatrix he f 0 + a 1 • torsionBasisMatrix he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hAction4 : ∀ k, e (torsionBasisMatrix he f k) = f (e (Pi.single k 1)) :=
    fun k => (exists_torsion_basis_preimage_of_map he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], hIndexJ,
    map_add, map_zmod_smul_eq_val_nsmul, map_zmod_smul_eq_val_nsmul, hAction4, hAction4, map_add,
        map_zmod_smul_eq_val_nsmul, map_zmod_smul_eq_val_nsmul,
    map_add, map_nsmul, map_nsmul]

lemma rotate_matrix_mul_self {e : (Fin 2 → ZMod p) →+ GeometricPoints gaussianCurve}
    (he : IsTorsionBasis gaussianCurve p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    torsionBasisMatrix he (rotateHom hi) * torsionBasisMatrix he (rotateHom hi) = -1 := by
  have key : ∀ a, a ᵥ* (torsionBasisMatrix he (rotateHom hi) * torsionBasisMatrix he (rotateHom hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, torsion_matrix_apply, torsion_matrix_apply, map_neg]
    exact rotate_rotate hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma anisotropic_traceless_of_sq_neg_one {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : J * J = -1)
    (hp : p % 4 = 3) : IsAnisotropicTraceless J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have hZeroAux := congrFun (congrFun hIndexJ 0) 0
  have hPair2 := congrFun (congrFun hIndexJ 0) 1
  have hAux2 := congrFun (congrFun hIndexJ 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hZeroAux hPair2 hAux2
  have hStepError : J 0 0 + J 1 1 = 0 := by
    by_contra hNonzero
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hPair2 : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right hNonzero
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination hAux2 : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right hNonzero
    exact hsq (J 0 0) (by rw [hb] at hZeroAux; linear_combination hZeroAux)
  refine ⟨by rw [trace_fin_two]; exact hStepError, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + hZeroAux - J 0 0 * hStepError

lemma cartan_image_of_rotation (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ GeometricPoints gaussianCurve} (he : IsTorsionBasis gaussianCurve p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : HasCartanNormalizerImage gaussianCurve p := by
  refine ⟨e, torsionBasisMatrix he (rotateHom hi), he,
    anisotropic_traceless_of_sq_neg_one (rotate_matrix_mul_self he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := galois_rotate_up_to_sign σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [torsion_matrix_apply, torsion_matrix_apply]
  change galoisAction _ σ (rotate2 hi (e a)) = _ • rotate2 hi (e b)
  rw [hs, hab]

end GaussianCurveRotation

theorem gaussian_cartan_image_of_torsion : GaussianCartanImageFromTorsion := by
  intro hT p hp hFourBound
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : gaussianCurve.Δ ≠ 0 := by
    norm_num [gaussianCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ gaussianCurve p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact GaussianCurveRotation.cartan_image_of_rotation hFourBound he hi

end ArithmeticCore.ExtendedVars.RationalPlaces
