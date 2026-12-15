/- Reading edition
Constructs a unitary representation of SL2(𝔽ₚ) for primes p ≥ 5 using quadratic Gauss sums
and proves that multiplying its entries by p² gives cyclotomic integers.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Matrix
open scoped MatrixGroups

namespace FiniteWeilRepresentation

variable {p : ℕ} [Fact p.Prime]

def scaledAddChar2 (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹

theorem scaledAddChar_apply (t : ZMod p) : scaledAddChar2 p t = scaledAddChar t := by
  simp [scaledAddChar2, scaledAddChar, AddChar.mulShift_apply]

theorem scaled_phase_add (u v : ZMod p) : scaledAddChar (u + v) = scaledAddChar u * scaledAddChar v := by
  simp only [← scaledAddChar_apply, AddChar.map_add_eq_mul]

theorem forty_eight_ne_zero (hp : 5 ≤ p) : (48 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 48 := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
  have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
  have hpr := (Fact.out : p.Prime)
  interval_cases p <;> simp_all (config := {decide := true})

theorem two_ne_zero_of_five_le (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  apply forty_eight_ne_zero hp
  have : (48 : ZMod p) = 2 * 24 := by norm_num
  rw [this, h, zero_mul]

theorem ringChar_ne_two (hp : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem scaledAddChar_isPrimitive (hp : 5 ≤ p) : (scaledAddChar2 p).IsPrimitive := by
  intro a ha
  rw [scaledAddChar2, AddChar.mulShift_mulShift]
  exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (inv_ne_zero (forty_eight_ne_zero hp)) ha)

def complexQuadraticChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem complexQuadraticChar_apply (a : ZMod p) : complexQuadraticChar p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [complexQuadraticChar, MulChar.ringHomComp_apply]

theorem complexQuadraticChar_isQuadratic : (complexQuadraticChar p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

theorem complexQuadraticChar_ne_one (hp : 5 ≤ p) : complexQuadraticChar p ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (ringChar_ne_two hp)
  intro h
  have := congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) h
  simp [complexQuadraticChar_apply, ha, MulChar.one_apply a.isUnit] at this
  norm_num at this

theorem quadratic_char_mul_self {a : ZMod p} (ha : a ≠ 0) : complexQuadraticChar p a * complexQuadraticChar p a = 1 := by
  rw [complexQuadraticChar_apply, ← Int.cast_mul, ← sq, quadraticChar_sq_one ha, Int.cast_one]

theorem quadratic_char_inv {a : ZMod p} (ha : a ≠ 0) : complexQuadraticChar p a⁻¹ = complexQuadraticChar p a := by
  have h1 : complexQuadraticChar p a * complexQuadraticChar p a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc complexQuadraticChar p a⁻¹ = complexQuadraticChar p a * complexQuadraticChar p a * complexQuadraticChar p a⁻¹ := by
        rw [quadratic_char_mul_self ha, one_mul]
    _ = complexQuadraticChar p a := by rw [mul_assoc, h1, mul_one]

def quadraticGaussSum (p : ℕ) [Fact p.Prime] : ℂ := gaussSum (complexQuadraticChar p) (scaledAddChar2 p)

theorem quadratic_gauss_sum_sq (hp : 5 ≤ p) : quadraticGaussSum p ^ 2 = complexQuadraticChar p (-1) * p := by
  have h := gaussSum_sq (complexQuadraticChar_ne_one hp) complexQuadraticChar_isQuadratic (scaledAddChar_isPrimitive hp)
  rw [ZMod.card] at h
  exact h

theorem quadratic_gauss_sum_ne_zero (hp : 5 ≤ p) : quadraticGaussSum p ≠ 0 := by
  intro h
  have h2 := quadratic_gauss_sum_sq hp
  rw [h, zero_pow two_ne_zero] at h2
  have hm1 : complexQuadraticChar p (-1) ≠ 0 := by
    intro h0
    have := quadratic_char_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_ne_zero hm1 hp0 h2.symm

theorem sum_scaled_phase_mul (hp : 5 ≤ p) (β : ZMod p) :
    ∑ z : ZMod p, scaledAddChar (z * β) = if β = 0 then (p : ℂ) else 0 := by
  simp_rw [← scaledAddChar_apply]
  rw [AddChar.sum_mulShift β (scaledAddChar_isPrimitive hp), ZMod.card]
  split_ifs <;> simp

theorem sum_sq_eq_quadratic_char_sum (hp : 5 ≤ p) (f : ZMod p → ℂ) :
    ∑ z : ZMod p, f (z ^ 2) = ∑ t : ZMod p, (complexQuadraticChar p t + 1) * f t := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun z : ZMod p => z ^ 2)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := quadraticChar_card_sqrts (ringChar_ne_two hp) t
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
    Finset.sum_const, nsmul_eq_mul, complexQuadraticChar_apply]
  congr 1
  have : ((Finset.univ.filter fun z : ZMod p => z ^ 2 = t).card : ℤ) = quadraticChar (ZMod p) t + 1 := by
    rw [← hc, Set.toFinset_ofPred]
  exact_mod_cast this

theorem sum_scaled_phase_mul_sq (hp : 5 ≤ p) {α : ZMod p} (hα : α ≠ 0) :
    ∑ z : ZMod p, scaledAddChar (α * z ^ 2) = complexQuadraticChar p α * quadraticGaussSum p := by
  rw [sum_sq_eq_quadratic_char_sum hp (fun t => scaledAddChar (α * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have h0 : ∑ t : ZMod p, scaledAddChar (α * t) = 0 := by
    simp_rw [mul_comm α]
    rw [sum_scaled_phase_mul hp, ite_eq_right_iff.2 fun h => absurd h hα]
  have h1 : ∑ t : ZMod p, complexQuadraticChar p t * scaledAddChar (α * t) =
      gaussSum (complexQuadraticChar p) ((scaledAddChar2 p).mulShift (Units.mk0 α hα)) := by
    simp [gaussSum, AddChar.mulShift_apply, scaledAddChar_apply]
  rw [h0, add_zero, h1, gaussSum_mulShift_eq, complexQuadraticChar_isQuadratic.inv, quadraticGaussSum]
  rfl

theorem sum_scaled_phase_sq (hp : 5 ≤ p) : ∑ z : ZMod p, scaledAddChar (z ^ 2) = quadraticGaussSum p := by
  simpa using sum_scaled_phase_mul_sq hp (α := 1) one_ne_zero

theorem star_quadratic_gauss_sum (hp : 5 ≤ p) : star (quadraticGaussSum p) = complexQuadraticChar p (-1) * quadraticGaussSum p := by
  rw [← sum_scaled_phase_mul_sq hp (neg_ne_zero.mpr one_ne_zero), ← sum_scaled_phase_sq hp, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← scaledAddChar_apply, ← scaledAddChar_apply, neg_one_mul, AddChar.map_neg_eq_conj]
  rfl


theorem mul_apply' (s g : SL(2, ZMod p)) (i j : Fin 2) : (s * g) i j = s i 0 * g 0 j + s i 1 * g 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_fin_two_eq_one (g : SL(2, ZMod p)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

theorem inv_gauss_sum_sq_mul_prime (hp : 5 ≤ p) : (quadraticGaussSum p)⁻¹ ^ 2 * p = complexQuadraticChar p (-1) := by
  have hm := quadratic_char_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [inv_pow, quadratic_gauss_sum_sq hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp0, mul_one]
  calc (complexQuadraticChar p (-1))⁻¹ = (complexQuadraticChar p (-1))⁻¹ * (complexQuadraticChar p (-1) * complexQuadraticChar p (-1)) := by
        rw [hm, mul_one]
    _ = complexQuadraticChar p (-1) := by
        rw [← mul_assoc, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hm), one_mul]

def weilMatrix (g : SL(2, ZMod p)) : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun x y =>
  if g 1 0 = 0 then
    (if y = g 0 0 * x then complexQuadraticChar p (g 0 0) * scaledAddChar (g 0 0 * g 0 1 * x ^ 2) else 0)
  else (quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 1 0) * scaledAddChar ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)

theorem weilMatrix_apply_of_lowerLeft_zero {g : SL(2, ZMod p)} (hg : g 1 0 = 0) (x y : ZMod p) :
    weilMatrix g x y =
      if y = g 0 0 * x then complexQuadraticChar p (g 0 0) * scaledAddChar (g 0 0 * g 0 1 * x ^ 2) else 0 := by
  simp [weilMatrix, hg]

theorem weilMatrix_apply_of_lowerLeft_ne_zero {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) (x y : ZMod p) :
    weilMatrix g x y = (quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 1 0) *
      scaledAddChar ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0) := by
  simp [weilMatrix, hg]

theorem upper_triangular_weil_mul_apply {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : ZMod p) : (weilMatrix s * K) x y =
      complexQuadraticChar p (s 0 0) * scaledAddChar (s 0 0 * s 0 1 * x ^ 2) * K (s 0 0 * x) y := by
  simp [Matrix.mul_apply, weilMatrix_apply_of_lowerLeft_zero hs, ite_mul, zero_mul, Finset.sum_ite_eq']

theorem weilMatrix_mul_of_upper_triangular {s : SL(2, ZMod p)} (hs : s 1 0 = 0) (g : SL(2, ZMod p)) :
    weilMatrix (s * g) = weilMatrix s * weilMatrix g := by
  have hds := det_fin_two_eq_one s
  rw [hs, mul_zero, sub_zero] at hds
  have ha : s 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hds
  have hd : s 1 1 = (s 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hds
  have hTopLeft : (s * g) 0 0 = s 0 0 * g 0 0 + s 0 1 * g 1 0 := mul_apply' s g 0 0
  have hEntry01 : (s * g) 0 1 = s 0 0 * g 0 1 + s 0 1 * g 1 1 := mul_apply' s g 0 1
  have hEntry2 : (s * g) 1 0 = (s 0 0)⁻¹ * g 1 0 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  have hPowEq : (s * g) 1 1 = (s 0 0)⁻¹ * g 1 1 := by rw [mul_apply', hs, hd, zero_mul, zero_add]
  ext x y
  rw [upper_triangular_weil_mul_apply hs]
  by_cases hg : g 1 0 = 0
  · have third_joint_of_generation_and_bounds := det_fin_two_eq_one g
    rw [hg, mul_zero, sub_zero] at third_joint_of_generation_and_bounds
    have hsg : (s * g) 1 0 = 0 := by rw [hEntry2, hg, mul_zero]
    rw [weilMatrix_apply_of_lowerLeft_zero hsg, weilMatrix_apply_of_lowerLeft_zero hg, hTopLeft, hEntry01, hg, mul_zero, add_zero]
    by_cases hy : y = s 0 0 * g 0 0 * x
    · have hy' : y = g 0 0 * (s 0 0 * x) := by rw [hy]; ring
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hy'), map_mul]
      have : scaledAddChar (s 0 0 * g 0 0 * (s 0 0 *  g 0 1 + s 0 1 * g 1 1) * x ^ 2) =
          scaledAddChar (s 0 0 * s 0 1 * x ^ 2) * scaledAddChar (g 0 0 * g 0 1 * (s 0 0 * x) ^ 2) := by
        rw [← scaled_phase_add]
        congr 1
        linear_combination s 0 0 * s 0 1 * x ^ 2 * third_joint_of_generation_and_bounds
      rw [this]
      ring
    · have hy' : ¬ y = g 0 0 * (s 0 0 * x) := fun h => hy (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false hy'), mul_zero]
  · have hNonzero : (s * g) 1 0 ≠ 0 := by rw [hEntry2]; exact mul_ne_zero (inv_ne_zero ha) hg
    rw [weilMatrix_apply_of_lowerLeft_ne_zero hNonzero, weilMatrix_apply_of_lowerLeft_ne_zero          hg, hTopLeft, hEntry2, hPowEq, map_mul, quadratic_char_inv ha]
    have : scaledAddChar (((s 0 0 * g 0 0 +     s 0 1 * g 1 0) * x ^ 2 - 2 * x * y + (s 0 0)⁻¹ * g 1 1 * y ^ 2) /
        ((s 0 0)⁻¹ * g 1 0)) = scaledAddChar    (s 0 0 * s 0 1 * x ^ 2) *
          scaledAddChar ((g 0 0 * (s 0 0 *      x) ^ 2 - 2 * (s 0 0 * x) * y + g 1 1 * y ^ 2) / g 1 0) := by
      rw [← scaled_phase_add]
      congr 1
      field_simp
      ring
    rw [this]
    ring

def weylElement2 (p : ℕ) [Fact p.Prime] : SL(2, ZMod p) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem weylElement_entries : (weylElement2 p) 0 0 = 0 ∧ (weylElement2 p) 0 1 = -1 ∧ (weylElement2 p) 1 0 = 1 ∧
    (weylElement2 p) 1 1 = 0 := by
  simp [weylElement2]

theorem weilMatrix_weyl_mul (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    weilMatrix (weylElement2 p * g) = weilMatrix (weylElement2 p) * weilMatrix g := by
  obtain ⟨hPart1, hValZeroOne, hValOneZero, hRest4⟩ := weylElement_entries (p := p)
  have hw : ∀ x z : ZMod p, weilMatrix (weylElement2 p) x z = (quadraticGaussSum p)⁻¹ * scaledAddChar (-2 * x * z) := by
    intro x z
    rw [weilMatrix_apply_of_lowerLeft_ne_zero (by rw [hValOneZero]; exact one_ne_zero), hPart1, hValOneZero, hRest4, map_one, mul_one]
    congr 2
    ring
  have hTopLeft : (weylElement2 p * g) 0 0 = - g 1 0 := by rw [mul_apply', hPart1, hValZeroOne]; ring
  have hEntry01 : (weylElement2 p * g) 0 1 = - g 1 1 := by rw [mul_apply', hPart1, hValZeroOne]; ring
  have hEntry2 : (weylElement2 p * g) 1 0 = g 0 0 := by rw [mul_apply', hValOneZero, hRest4]; ring
  have hPowEq : (weylElement2 p * g) 1 1 = g 0 1 := by rw [mul_apply', hValOneZero, hRest4]; ring
  have hG := quadratic_gauss_sum_ne_zero hp
  have third_joint_of_generation_and_bounds := det_fin_two_eq_one g
  ext x y
  simp only [Matrix.mul_apply, hw]
  by_cases hc : g 1 0 = 0
  ·
    rw [hc, mul_zero, sub_zero] at third_joint_of_generation_and_bounds
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one third_joint_of_generation_and_bounds
    rw [weilMatrix_apply_of_lowerLeft_ne_zero (by rw [hEntry2]; exact ha), hTopLeft, hEntry2, hPowEq]
    simp only [weilMatrix_apply_of_lowerLeft_zero hc, mul_ite, mul_zero]
    have hz : ∀ z : ZMod p, (y = g 0 0 * z) ↔ (z = (g 0 0)⁻¹ * y) := by
      intro z
      constructor
      · intro h; rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hc, neg_zero, zero_mul, zero_sub]
    have : scaledAddChar ((-(2 * x * y) + g 0 1 * y ^ 2) / g 0 0) =
        scaledAddChar (-2 * x * ((g 0 0)⁻¹ * y)) * scaledAddChar (g 0 0 * g 0 1 * ((g 0 0)⁻¹ * y) ^ 2) := by
      rw [← scaled_phase_add]
      congr 1
      field_simp
    rw [this]
    ring
  · by_cases ha : g 0 0 = 0
    ·
      rw [weilMatrix_apply_of_lowerLeft_zero (by rw [hEntry2]; exact ha), hTopLeft, hEntry01]
      simp only [weilMatrix_apply_of_lowerLeft_ne_zero hc]
      have key : ∀ z : ZMod p, (quadraticGaussSum p)⁻¹ * scaledAddChar (-2 * x * z) * ((quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 1 0) *
          scaledAddChar ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (quadraticGaussSum p)⁻¹ ^ 2 * complexQuadraticChar p (g 1 0) * scaledAddChar (g 1 1 * y ^ 2 / g 1 0) *
            scaledAddChar (z * (-2 * x - 2 * y / g 1 0)) := by
        intro z
        have : scaledAddChar (-2 * x * z) * scaledAddChar ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            scaledAddChar (g 1 1 * y ^ 2 / g 1 0) * scaledAddChar (z * (-2 * x - 2 * y / g 1 0)) := by
          rw [← scaled_phase_add, ← scaled_phase_add]
          congr 1
          rw [ha]
          field_simp
          ring
        linear_combination (quadraticGaussSum p)⁻¹ ^ 2 * complexQuadraticChar p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum, sum_scaled_phase_mul hp]
      have h2 := two_ne_zero_of_five_le hp
      have hCompare : (-2 * x - 2 * y / g 1 0 = 0) ↔ (y = -g 1 0 * x) := by
        have hr : -2 * x - 2 * y / g 1 0 = -(2 * (g 1 0 * x + y)) / g 1 0 := by
          field_simp
          ring
        rw [hr, neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hc, mul_eq_zero, or_iff_right h2]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      by_cases hy : y = -g 1 0 * x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true (hCompare.2 hy)), hy]
        have hχ : complexQuadraticChar p (-g 1 0) = complexQuadraticChar p (-1) * complexQuadraticChar p (g 1 0) := by
          rw [← map_mul, neg_one_mul]
        have hψ : g 1 1 * (-g 1 0 * x) ^ 2 / g 1 0 = -g 1 0 * -g 1 1 * x ^ 2 := by
          field_simp
        rw [hχ, hψ, ← inv_gauss_sum_sq_mul_prime hp]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy (hCompare.1 h))),
          mul_zero]
    ·
      rw [weilMatrix_apply_of_lowerLeft_ne_zero (by rw [hEntry2]; exact ha), hTopLeft, hEntry2, hPowEq]
      simp only [weilMatrix_apply_of_lowerLeft_ne_zero hc]
      have hb : g 0 1 = (g 0 0 * g 1 1 - 1) / g 1 0 := by
        rw [eq_div_iff hc]
        linear_combination -third_joint_of_generation_and_bounds
      have key : ∀ z : ZMod p, (quadraticGaussSum p)⁻¹ * scaledAddChar (-2 * x * z) * ((quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 1 0) *
          scaledAddChar ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0)) =
          (quadraticGaussSum p)⁻¹ ^ 2 * complexQuadraticChar p (g 1 0) *
            scaledAddChar ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
            scaledAddChar (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
        intro z
        have : scaledAddChar (-2 * x * z) * scaledAddChar ((g 0 0 * z ^ 2 - 2 * z * y + g 1 1 * y ^ 2) / g 1 0) =
            scaledAddChar ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              scaledAddChar (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) := by
          rw [← scaled_phase_add, ← scaled_phase_add]
          congr 1
          rw [hb]
          field_simp
          ring
        linear_combination (quadraticGaussSum p)⁻¹ ^ 2 * complexQuadraticChar p (g 1 0) * this
      simp only [key]
      rw [← Finset.mul_sum]
      have hshift : ∑ z : ZMod p, scaledAddChar (g 0 0 / g 1 0 * (z - (g 1 0 * x + y) / g 0 0) ^ 2) =
          ∑ z : ZMod p, scaledAddChar (g 0 0 / g 1 0 * z ^ 2) :=
        Fintype.sum_equiv (Equiv.subRight ((g 1 0 * x + y) / g 0 0)) _ _ (fun z => rfl)
      have hχ : complexQuadraticChar p (g 0 0 / g 1 0) = complexQuadraticChar p (g 0 0) * complexQuadraticChar p (g 1 0) := by
        rw [div_eq_mul_inv, map_mul, quadratic_char_inv hc]
      rw [hshift, sum_scaled_phase_mul_sq hp (div_ne_zero ha hc), hχ]
      have hcc := quadratic_char_mul_self hc
      calc (quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 0 0) *
            scaledAddChar ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0)
          = (quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 0 0) *
            scaledAddChar ((-g 1 0 * x ^ 2 - 2 * x * y + g 0 1 * y ^ 2) / g 0 0) *
              ((complexQuadraticChar p (g 1 0) * complexQuadraticChar p (g 1 0)) * ((quadraticGaussSum p)⁻¹ * quadraticGaussSum p)) := by
            rw [hcc, inv_mul_cancel₀ hG, mul_one, mul_one]
        _ = _ := by ring

def upperTriangularElement (t b : ZMod p) (ht : t ≠ 0) : SL(2, ZMod p) :=
  ⟨!![t, b; 0, t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

theorem exists_upper_triangular_weyl_decomposition {g : SL(2, ZMod p)} (hc : g 1 0 ≠ 0) :
    ∃ u v : SL(2, ZMod p), u 1 0 = 0 ∧ v 1 0 = 0 ∧ g = u * (weylElement2 p * v) := by
  refine ⟨upperTriangularElement 1 (g 0 0 / g 1 0) one_ne_zero, upperTriangularElement (g 1 0) (g 1 1) hc, by simp [upperTriangularElement],
    by simp [upperTriangularElement], ?_⟩
  have third_joint_of_generation_and_bounds := det_fin_two_eq_one g
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply'] <;> simp [upperTriangularElement, weylElement2]
  · field_simp
  · field_simp
    linear_combination -third_joint_of_generation_and_bounds

theorem weilMatrix_mul (hp : 5 ≤ p) (g h : SL(2, ZMod p)) :
    weilMatrix (g * h) = weilMatrix g * weilMatrix h := by
  by_cases hc : g 1 0 = 0
  · exact weilMatrix_mul_of_upper_triangular hc h
  · obtain ⟨u, v, hu, hWitness, rfl⟩ := exists_upper_triangular_weyl_decomposition hc
    simp only [mul_assoc, weilMatrix_mul_of_upper_triangular hu, weilMatrix_mul_of_upper_triangular hWitness, weilMatrix_weyl_mul hp]

theorem scaled_phase_zero : scaledAddChar (0 : ZMod p) = 1 := by
  rw [← scaledAddChar_apply, AddChar.map_zero_eq_one]

theorem weilMatrix_one : weilMatrix (1 : SL(2, ZMod p)) = 1 := by
  have h : (1 : SL(2, ZMod p)) 1 0 = 0 := by simp
  ext x y
  rw [weilMatrix_apply_of_lowerLeft_zero h]
  simp [Matrix.one_apply, eq_comm, scaled_phase_zero]

theorem slTwo_inv_entries (g : SL(2, ZMod p)) : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧
    g⁻¹ 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem star_complexQuadraticChar (a : ZMod p) : star (complexQuadraticChar p a) = complexQuadraticChar p a := by
  rw [complexQuadraticChar_apply]
  simp

theorem star_scaled_phase (t : ZMod p) : star (scaledAddChar t) = scaledAddChar (-t) := by
  rw [← scaledAddChar_apply, ← scaledAddChar_apply, AddChar.map_neg_eq_conj]
  rfl

theorem star_inv_gauss_sum (hp : 5 ≤ p) : star (quadraticGaussSum p)⁻¹ = complexQuadraticChar p (-1) * (quadraticGaussSum p)⁻¹ := by
  have hm := quadratic_char_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [star_inv₀, star_quadratic_gauss_sum hp, mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right hm

theorem weilMatrix_conjTranspose (hp : 5 ≤ p) (g : SL(2, ZMod p)) : (weilMatrix g)ᴴ = weilMatrix g⁻¹ := by
  obtain ⟨hgSpec12, hCoordIndep, gamma_two_le_two_pow_I_two, second_offset_lt_two_pow_second_width⟩ := slTwo_inv_entries g
  have third_joint_of_generation_and_bounds := det_fin_two_eq_one g
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hc : g 1 0 = 0
  · have hci : g⁻¹ 1 0 = 0 := by rw [gamma_two_le_two_pow_I_two, hc, neg_zero]
    rw [hc, mul_zero, sub_zero] at third_joint_of_generation_and_bounds
    have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one third_joint_of_generation_and_bounds
    have hd : g 1 1 = (g 0 0)⁻¹ := eq_inv_of_mul_eq_one_right third_joint_of_generation_and_bounds
    rw [weilMatrix_apply_of_lowerLeft_zero hc, weilMatrix_apply_of_lowerLeft_zero       hci, hgSpec12, hCoordIndep, hd, quadratic_char_inv ha]
    by_cases hx : x = g 0 0 * y
    · have hy : y = (g 0 0)⁻¹ * x := by rw [hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hy), star_mul',
        star_complexQuadraticChar, star_scaled_phase,                hx]
      congr 2
      field_simp
    · have hy : ¬ y = (g 0 0)⁻¹ * x := fun h => hx (by rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy), star_zero]
  · have hci : g⁻¹ 1 0 ≠ 0 := by rw [gamma_two_le_two_pow_I_two]; exact neg_ne_zero.mpr hc
    rw [weilMatrix_apply_of_lowerLeft_ne_zero hc, weilMatrix_apply_of_lowerLeft_ne_zero       hci, hgSpec12, gamma_two_le_two_pow_I_two, second_offset_lt_two_pow_second_width, star_mul', star_mul', star_inv_gauss_sum hp,
      star_complexQuadraticChar, star_scaled_phase]
    have hχ : complexQuadraticChar p (-g 1     0) = complexQuadraticChar p (-1) * complexQuadraticChar p (g 1 0) := by
      rw [← map_mul, neg_one_mul]
    rw [hχ]
    have : -((g 0 0 * y ^ 2 - 2 * y * x + g 1 1 * x ^ 2) / g 1 0) =
        (g 1 1 * x ^ 2 - 2 * x * y + g 0 0 * y ^ 2) / -g 1 0 := by
      rw [div_neg, neg_inj]
      ring
    rw [this]
    ring

theorem weilMatrix_mul_conjTranspose (hp : 5 ≤ p) (g : SL(2, ZMod p)) :
    weilMatrix g * (weilMatrix g)ᴴ = 1 := by
  rw [weilMatrix_conjTranspose hp, ← weilMatrix_mul hp, mul_inv_cancel, weilMatrix_one]

theorem scaled_phase_mem_cyclotomic_ring (t : ZMod p) : scaledAddChar t ∈ cyclotomicIntegers p := by
  have h : ∀ u : ZMod p, (ZMod.stdAddChar u : ℂ) = ZMod.stdAddChar (1 : ZMod p) ^ u.val := by
    intro u
    have e : ((u.val : ℕ) : ZMod p) = u.val • (1 : ZMod p) := (nsmul_one _).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val u, e]
    exact AddChar.map_nsmul_eq_pow _ _ _
  unfold scaledAddChar cyclotomicIntegers
  rw [h ((48 : ZMod p)⁻¹ * t)]
  exact pow_mem (Subring.subset_closure (Set.mem_singleton (ZMod.stdAddChar (1 : ZMod p) : ℂ))) _

theorem quadratic_char_mem_cyclotomic_ring (a : ZMod p) : complexQuadraticChar p a ∈ cyclotomicIntegers p := by
  rw [complexQuadraticChar_apply]
  exact intCast_mem _ _

theorem gauss_sum_mem_cyclotomic_ring : quadraticGaussSum p ∈ cyclotomicIntegers p := by
  refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ (quadratic_char_mem_cyclotomic_ring a) ?_
  rw [scaledAddChar_apply]
  exact scaled_phase_mem_cyclotomic_ring a

theorem prime_sq_mul_inv_gauss_sum (hp : 5 ≤ p) : (p : ℂ) ^ 2 * (quadraticGaussSum p)⁻¹ = p * complexQuadraticChar p (-1) * quadraticGaussSum p := by
  have hGSq := quadratic_gauss_sum_sq hp
  have hm := quadratic_char_mul_self (p := p) (neg_ne_zero.mpr one_ne_zero)
  rw [mul_comm, inv_mul_eq_iff_eq_mul₀ (quadratic_gauss_sum_ne_zero hp)]
  linear_combination (-(p : ℂ) * complexQuadraticChar p (-1)) * hGSq - (p : ℂ) ^ 2 * hm

theorem prime_sq_mul_weil_entry_mem_ring (hp : 5 ≤ p) (g : SL(2, ZMod p)) (x y : ZMod p) :
    (p : ℂ) ^ 2 * weilMatrix g x y ∈ cyclotomicIntegers p := by
  have hpPow : ((p : ℂ) ^ 2) ∈ cyclotomicIntegers p := Subring.pow_mem _ (natCast_mem _ p) _
  by_cases hc : g 1 0 = 0
  · rw [weilMatrix_apply_of_lowerLeft_zero hc]
    split_ifs
    · exact Subring.mul_mem _ hpPow (Subring.mul_mem _ (quadratic_char_mem_cyclotomic_ring _) (scaled_phase_mem_cyclotomic_ring _))
    · rw [mul_zero]
      exact Subring.zero_mem _
  · rw [weilMatrix_apply_of_lowerLeft_ne_zero hc, ← mul_assoc, ← mul_assoc, prime_sq_mul_inv_gauss_sum hp]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _
      (natCast_mem _ p) (quadratic_char_mem_cyclotomic_ring _)) gauss_sum_mem_cyclotomic_ring) (quadratic_char_mem_cyclotomic_ring _)) (scaled_phase_mem_cyclotomic_ring _)

def weilRepresentation (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ where
  toFun := weilMatrix
  map_one' := weilMatrix_one
  map_mul' := weilMatrix_mul hp

theorem weilRepresentation_spec (hp : 5 ≤ p) : IsWeilRepresentation (weilRepresentation p hp) :=
  ⟨fun g => weilMatrix_mul_conjTranspose hp g, fun g x y => prime_sq_mul_weil_entry_mem_ring hp g x y,
    fun g hg => ⟨(quadraticGaussSum p)⁻¹ * complexQuadraticChar p (g 1 0), fun x y => weilMatrix_apply_of_lowerLeft_ne_zero hg x y⟩,
    fun g hg => ⟨complexQuadraticChar p (g 0 0), fun h => by rw [h, map_one], fun x y => weilMatrix_apply_of_lowerLeft_zero hg x y⟩⟩

end FiniteWeilRepresentation

theorem exists_weil_representation : FiniteWeilRepresentation := fun p _ hp => ⟨FiniteWeilRepresentation.weilRepresentation p hp, FiniteWeilRepresentation.weilRepresentation_spec hp⟩


end ArithmeticResults
