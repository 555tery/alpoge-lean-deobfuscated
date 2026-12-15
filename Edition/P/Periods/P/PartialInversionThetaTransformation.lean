/- Reading edition
Derives the theta transformation formula for inversion in one coordinate by splitting the
series into one-dimensional Jacobi theta sums and tracking the symplectic coordinate
change.
-/

import P.ExplicitBounds.T.ThetaTranslationFourierDecomposition
import P.Periods.I.IntegralThetaTransformationLaws
import P.Periods.T.ThetaReductionAndPeriodCoordinates

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def partialInversionLinearMap (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem update_eq_add_single_sub {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem symplectic_pairing_rotate_coord (i : ν) (a b : RealCoordinatePair ν) :
    symplecticPairing3 (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = symplecticPairing3 a b := by
  simp only [symplecticPairing3, update_eq_add_single_sub, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def partialInversionCorrespondence (i : ν) : SymplecticAutomorphism ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  unitCharacteristic := 0
  inverseMap l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, integerToRealPair]⟩
  forwardMap l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, integerToRealPair]⟩
  sym_map := symplectic_pairing_rotate_coord i

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_im_pos (h : IsPeriodMatrix W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_ne_zero2 (h : IsPeriodMatrix W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using diagonal_im_pos h i

theorem det_partialInversionLinearMap (i : ν) (W : Matrix ν ν ℂ) : (partialInversionLinearMap i W).det = 1 / W i i := by
  rw [partialInversionLinearMap, ← cramer_apply, cramer_one]
  simp

theorem partialInversionLinearMap_mulVec (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (partialInversionLinearMap i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (partialInversionLinearMap i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, update_eq_add_single_sub, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem partialInversionMatrix_mulVec_update (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    partialInversion i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [update_eq_add_single_sub x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (partialInversion j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [partialInversion, hk]; ring
    rw [Pi.add_apply, this]
    simp [partialInversion]; ring
  · have : (partialInversion i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [partialInversion, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [partialInversion, hj]; ring

theorem period_map_partial_inversion2 (h : IsPeriodMatrix W) (i : ν) (a : RealCoordinatePair ν) :
    periodMap (partialInversion i W) ((partialInversionCorrespondence i).map a) = partialInversionLinearMap i W *ᵥ periodMap W
      a := by
  have hτ := diagonal_ne_zero2 h i
  have hx : Function.update (complexifyVector a.1) i 0 i = 0 := Function.update_self ..
  have e1 : complexifyVector ((partialInversionCorrespondence i).map a).1 = Function.update
    (Function.update (complexifyVector a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexifyVector, partialInversionCorrespondence]
  have e2 : complexifyVector ((partialInversionCorrespondence i).map a).2 = Function.update (complexifyVector a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexifyVector, partialInversionCorrespondence]
  have e3 (j : ν) :
    (W *ᵥ Function.update (complexifyVector a.1) i 0) j = (W *ᵥ complexifyVector a.1) j - W j i * a.1
    i := by
    rw [update_eq_add_single_sub, mulVec_add]
    simp [complexifyVector]; ring
  funext j
  rw [partialInversionLinearMap_mulVec, periodMap, e1, e2, partialInversionMatrix_mulVec_update W hx]
  by_cases hj : j = i
  · subst hj
    simp only [periodMap, Pi.add_apply, Function.update_self, e3, ite_true, complexifyVector]
    field_simp; ring
  · simp only [periodMap, Pi.add_apply, Function.update_of_ne hj, e3, hj, ite_false,
      complexifyVector]
    field_simp; ring

omit [Fintype ν] in
private theorem isSymm_partialInversionMatrix (h : W.IsSymm) (i : ν) : (partialInversion i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [partialInversion, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem partial_inversion_quadratic_form (h : IsPeriodMatrix W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ partialInversion i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [partialInversionMatrix_mulVec_update W hx, update_eq_add_single_sub x, add_dotProduct, single_dotProduct,
    Function.update_self,
    update_eq_add_single_sub, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem isPeriodMatrix_partialInversionMatrix (h : IsPeriodMatrix W) (i : ν) :
    IsPeriodMatrix (partialInversion i W) := by
  have hs := isSymm_partialInversionMatrix h.1 i
  have hτ := diagonal_ne_zero2 h i
  have hp := diagonal_im_pos h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (complexifyVector y ⬝ᵥ Ω *ᵥ complexifyVector y).im := by
    rw [im_complexify_dot_product, im_mul_vec_complexify, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : complexifyVector x' i = 0 := by simp [complexifyVector, hx']
  have e1 : complexifyVector x = Function.update (complexifyVector x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexifyVector, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ complexifyVector x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ complexifyVector x') i) / W i i, by field_simp; ring⟩
  have e2 : complexifyVector (x' + Pi.single i s.re) = complexifyVector x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexifyVector]
  have e3 : complexifyVector x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ complexifyVector x') i := by
    rw [dot_product_mul_vec_comm_of_symm h.1, single_dotProduct]
  have hEstimate12 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (partialInversion i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, partial_inversion_quadratic_form h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, e3,
      single_dotProduct, Pi.add_apply, hEstimate12, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have hReZero : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [hReZero] using hy
    have hIm3 : s.im ≠ 0 := fun hIm3 => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext hReZero hIm3
      by_cases hj : j = i
      · have : complexifyVector (0          : ν → ℝ) = 0 := by funext k; simp [complexifyVector]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem partial_inversion_twice {i : ν} (hτ : W i i ≠ 0) :
    partialInversion i (partialInversion i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [partialInversion, hj, hk] <;> field_simp
  ring

theorem exists_partial_inversion_preimage (h : IsPeriodMatrix W) (i : ν) :
    ∃ Z, IsPeriodMatrix Z ∧ partialInversion i Z = W := by
  have h2 := isPeriodMatrix_partialInversionMatrix (isPeriodMatrix_partialInversionMatrix h i) i
  refine ⟨_, isPeriodMatrix_partialInversionMatrix h2 i, ?_⟩
  rw [partial_inversion_twice (diagonal_ne_zero2 h2 i), partial_inversion_twice (diagonal_ne_zero2 h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def splitIntegerCoordinate (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem theta_exponent_add_single (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    dot_product_mul_vec_comm_of_symm h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem dotProduct_partialInversionLinearMap (h : IsPeriodMatrix W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ partialInversionLinearMap i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diagonal_ne_zero2 h i
  have e : partialInversionLinearMap i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [partialInversionLinearMap_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dot_product_mul_vec_comm_of_symm h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_eq_tsum_jacobiTheta (h : IsPeriodMatrix W) (i : ν) (z : ν → ℂ) : thetaSeries3 W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    expPiI ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := exists_pos_def_l1_lower_bound h.2
  have hs : Summable fun l : ν → ℤ =>
    expPiI ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_exp_neg_lattice_l1.mul_left _) fun l =>
      theta_term_norm_le_exp_decay (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [thetaSeries3, ← (splitIntegerCoordinate i).tsum_eq]
  refine ((splitIntegerCoordinate i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((splitIntegerCoordinate i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [splitIntegerCoordinate, m.2]
    · simp [splitIntegerCoordinate, hj]
  simp only [Function.comp_apply, e]
  rw [theta_exponent_add_single h.1, exp_pi_i_add, jacobiTheta₂_term]
  simp only [expPiI]
  congr 2
  ring

private theorem theta_partial_inversion_formula (h : IsPeriodMatrix W) (i : ν) (z : ν → ℂ) :
    thetaSeries3 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * expPiI (-(z i ^ 2 / W i i)) * thetaSeries3
      (partialInversion i W) (partialInversionLinearMap i W *ᵥ z) := by
  have h0 := diagonal_ne_zero2 h i
  rw [theta_eq_tsum_jacobiTheta h i, theta_eq_tsum_jacobiTheta (isPeriodMatrix_partialInversionMatrix h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : partialInversion i W *ᵥ x = partialInversionLinearMap i W *ᵥ W *ᵥ x := by
    have e := partialInversionMatrix_mulVec_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, partialInversionLinearMap_mulVec]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : partialInversion i W i i = -1 / W i i := by simp [partialInversion]
  have e3 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = expPiI
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [expPiI]
    congr 1
    ring
  have hEstimate12 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ partialInversionLinearMap i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [dotProduct_partialInversionLinearMap h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, e3, ← mulVec_smul, ← mulVec_add, partialInversionLinearMap_mulVec,
    partialInversionLinearMap_mulVec,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have hRelBound := congrArg expPiI hEstimate12
  rw [exp_pi_i_add, exp_pi_i_add] at hRelBound
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * hRelBound

theorem partial_inversion_theta_compatible (h : IsPeriodMatrix W) (i : ν) :
    (partialInversionCorrespondence i).ThetaTransforms W (partialInversion i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diagonal_ne_zero2 h i
  refine ⟨one_div_ne_zero ?_, ⟨partialInversionLinearMap i W, ?_, period_map_partial_inversion2 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_partialInversionLinearMap, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : scaledLatticePoint 2 (partialInversionCorrespondence i).unitCharacteristic = 0 := by
      rw [show (partialInversionCorrespondence i).unitCharacteristic = 0 from rfl]
      ext j <;> simp [scaledLatticePoint, integerToRealPair]
    have e1 : complexifyVector ((partialInversionCorrespondence i).map a).1 = complexifyVector a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((partialInversionCorrespondence i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [complexifyVector]
      · simp [complexifyVector, hj]
    have e2 : complexifyVector a.1 ⬝ᵥ periodMap W a + -(periodMap W a i ^ 2 / W i i) =
        complexifyVector ((partialInversionCorrespondence i).map a).1 ⬝ᵥ partialInversionLinearMap i W *ᵥ periodMap W a := by
      have e3 : periodMap W a i = (W *ᵥ complexifyVector a.1) i + a.2 i := rfl
      rw [dotProduct_partialInversionLinearMap h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, e3, complexifyVector,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, twisted_translate, add_zero, theta7, theta7, period_map_partial_inversion2 h,
      theta_partial_inversion_formula h i, ← e2, exp_pi_i_add]
    simp only [symplecticPairing3, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, exp_pi_i_zero]
    ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem TorsionCongruent.refl2 (n : ℕ) (a : RealCoordinatePair ν) : TorsionCongruent n a a :=
  ⟨0, by rw [scaledLatticePoint, lattice_cast_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem TorsionCongruent.trans {n : ℕ} {a b c : RealCoordinatePair ν} (h : TorsionCongruent n a b)
    (h' : TorsionCongruent n b c) :
    TorsionCongruent n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', scaledLatticePoint, scaledLatticePoint, scaledLatticePoint, lattice_cast_add,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem TorsionCongruent.of_two_of_even {n : ℕ} {a b : RealCoordinatePair ν} (hn : Even n) (h0 : n ≠ 0)
    (h : TorsionCongruent 2 a b) :
    TorsionCongruent n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have hCastNeZero : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaledLatticePoint, scaledLatticePoint, lattice_cast_zsmul, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem ThetaTransformation3.map_even_level_lattice_point (γ : ThetaTransformation3 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (scaledLatticePoint M l) = scaledLatticePoint M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.reducesIff M (scaledLatticePoint M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.of_two_of_even hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem ThetaTransformation3.exists_identity_change : ∃ γ : ThetaTransformation3 ν, ∀ Ω, γ.AffineCompatible Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, TorsionCongruent.refl2 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem ThetaTransformation3.exists_composite_change (γ δ : ThetaTransformation3 ν) :
    ∃ ε : ThetaTransformation3 ν, ∀ Ω W Z, γ.AffineCompatible Ω W → δ.AffineCompatible W Z → ε.AffineCompatible Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.reducesIff n _ _).trans (γ.reducesIff n a a'),
    ((δ.reducesIff 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.phaseNorm, δ.phaseNorm, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.map_even_level_lattice_point hM h0 l
      rw [mul_pow, hl, γ.phasePow M l hM, δ.phasePow M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end Reduction24

end
