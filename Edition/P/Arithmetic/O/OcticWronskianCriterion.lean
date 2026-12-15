/- Reading edition
Factors the Wronskian of three weighted eighth powers and combines local valuation
estimates with differential dependence arguments to establish the four-term octic
Wronskian criterion.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace wronskian_criterion2

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem place_algebra_map_eq_one {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem place_nat_cast_eq_one2 [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact place_algebra_map_eq_one hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem diff_const_mul (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem diff_pow_eight (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem diff_pow_five (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem deriv_mul2 (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem exists_const_mul_of_cross_deriv_eq (hF : RegularDerivationWithConstantKernel D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [deriv_mul2] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have e3 : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * e3
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem char_zero_of_base_char_zero [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem le_one_of_mul_le_left2 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def scaledWronskianQuotient (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem diff_three_term_octic [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := char_zero_of_base_char_zero (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, diff_const_mul, diff_const_mul, diff_const_mul, diff_pow_eight, diff_pow_eight, diff_pow_eight] at h1
  have hAuxBound : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hAuxBound
  linear_combination h1

theorem square_interp_cyclic [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    scaledWronskianQuotient D γ x y z = scaledWronskianQuotient D α y z x := by
  have e1 := diff_three_term_octic D h
  unfold scaledWronskianQuotient
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem three_term_octic_rotate {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem square_interp_scale (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    scaledWronskianQuotient D g (h * x) (h * y) (h * z) = scaledWronskianQuotient D g x y z / h ^ 5 := by
  unfold scaledWronskianQuotient
  rw [deriv_mul2, deriv_mul2]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem scaled_wronskian_quotient_one_le_one {u : Valuation F Γ} (hu : IsGeometricValuation K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (scaledWronskianQuotient D g x y 1) ≤ 1 := by
  unfold scaledWronskianQuotient
  rw [one_pow, mul_one, map_div₀, place_algebra_map_eq_one hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem square_interp_bounds_of_z_max {u : Valuation F Γ} (hu : IsGeometricValuation K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (scaledWronskianQuotient D γ x y z * x ^ 5) ≤ 1 ∧ u (scaledWronskianQuotient D γ x y z * y ^ 5) ≤ 1 ∧
      u (scaledWronskianQuotient D γ x y z * z ^ 5) ≤ 1 := by
  have huZ : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := le_one_of_mul_le_left2 huZ (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := le_one_of_mul_le_left2 huZ (by rw [← map_mul]; exact hyz)
  have f670928 : scaledWronskianQuotient D γ (z * x') (z * y') z = scaledWronskianQuotient D γ x' y' 1 / z ^ 5 := by
    rw [← square_interp_scale D γ hz, mul_one]
  have hp := scaled_wronskian_quotient_one_le_one D hu hreg hγ hx1 hy1
  have hRelBound : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [f670928, hRelBound, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [f670928, hRelBound, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem square_interp_bounds_of_octic [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (scaledWronskianQuotient D γ x y z * x ^ 5) ≤ 1 ∧ u (scaledWronskianQuotient D γ x y z * y ^ 5) ≤ 1 ∧
      u (scaledWronskianQuotient D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := square_interp_cyclic D hα hγ hx hz h
  have c2 := square_interp_cyclic D hβ hα hy hx (three_term_octic_rotate h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact square_interp_bounds_of_z_max D hu hreg hγ hz hxz hyz
    · have := square_interp_bounds_of_z_max D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := square_interp_bounds_of_z_max D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := square_interp_bounds_of_z_max D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem cross_deriv_eq_of_ternary_octic [CharZero K] (hF : RegularDerivationWithConstantKernel D) {α β γ :
    K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := char_zero_of_base_char_zero (K := K) (F := F)
  have key : scaledWronskianQuotient D γ x y z = 0 := by
    by_contra hNonzero
    obtain ⟨k1_2, hkBound5⟩ := hF.const (scaledWronskianQuotient D γ x y z * x ^ 5)
      (fun u hu => (square_interp_bounds_of_octic D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨k2, hkBound6⟩ := hF.const (scaledWronskianQuotient D γ x y z * y ^ 5)
      (fun u hu => (square_interp_bounds_of_octic D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F k1_2 * y ^ 5 = algebraMap K F k2 * x ^ 5 := by
      rw [← hkBound5, ← hkBound6]; ring
    have e' := congrArg D e
    rw [diff_const_mul, diff_const_mul, diff_pow_five, diff_pow_five] at e'
    have hk : algebraMap K F k1_2 ≠ 0 := by
      rw [← hkBound5]; exact mul_ne_zero hNonzero (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F k1_2 * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact hNonzero (by unfold scaledWronskianQuotient; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → scaledWronskianQuotient D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold scaledWronskianQuotient at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← square_interp_cyclic D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem all_minors_zero_of_one_zero2 [CharZero K] (hF : RegularDerivationWithConstantKernel D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (hLabelBound : derivativeBracket D a i j = 0) :
    ∀ p q, derivativeBracket D a p q = 0 := by
  unfold derivativeBracket at hLabelBound
  obtain ⟨r, hr⟩ := exists_const_mul_of_cross_deriv_eq D hF (hc i).2 (sub_eq_zero.1 hLabelBound)
  have hNonzero : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := cross_deriv_eq_of_ternary_octic D hF hNonzero (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := cross_deriv_eq_of_ternary_octic D hF (hc l).1 hNonzero (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have imported_bound_spec : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, diff_const_mul]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold derivativeBracket
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * imported_bound_spec q - a q * imported_bound_spec p
  simpa [(hc i).2] using h5

theorem all_minors_zero_of_one_zero [CharZero K] (hF : RegularDerivationWithConstantKernel D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (hLabelBound : derivativeBracket D a i j = 0) :
    ∀ p q, derivativeBracket D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hLabelBound hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound
    | exact all_minors_zero_of_one_zero2 D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hLabelBound

def tripleWronskian2 (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def mulDeriv (t : F) : F := t * D t

def octicSecondDerivFactor (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def reducedOcticWronskian (x y z : F) : F :=
  x ^ 2 * (mulDeriv D y * octicSecondDerivFactor D z - mulDeriv D z * octicSecondDerivFactor D y) - y ^ 2 *
      (mulDeriv D x * octicSecondDerivFactor D z - mulDeriv D z * octicSecondDerivFactor D x) +
    z ^ 2 * (mulDeriv D x * octicSecondDerivFactor D y - mulDeriv D y * octicSecondDerivFactor D x)

theorem diff_pow_seven (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem diff_weighted_eighth_power (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [diff_const_mul, diff_pow_eight, map_mul, map_ofNat]; ring

theorem diff_weighted_eighth_power_aux (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [diff_const_mul, deriv_mul2, diff_pow_seven]

theorem weighted_octic_wronskian_factor (hcLe2 constantFamily2 matrixCentralizer : K) (x y z : F) :
    tripleWronskian2 D (algebraMap K F hcLe2 * x ^ 8) (algebraMap K F constantFamily2 * y ^ 8)
        (algebraMap K F matrixCentralizer * z ^ 8) =
      64 * algebraMap K F (hcLe2 * constantFamily2 * matrixCentralizer) * (x * y * z) ^ 6 * reducedOcticWronskian D x y z := by
  unfold tripleWronskian2 reducedOcticWronskian mulDeriv octicSecondDerivFactor
  rw [diff_weighted_eighth_power, diff_weighted_eighth_power, diff_weighted_eighth_power, diff_weighted_eighth_power_aux,
      diff_weighted_eighth_power_aux, diff_weighted_eighth_power_aux]
  simp only [map_mul, map_ofNat]
  ring

theorem wronskian_signs_of_four_sum_zero (x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n :
    F) (h : x0 + x1 + scaled_C_zero_add_beta_le_C_zero_aux + cubic_constant_bound_le_n = 0) :
    tripleWronskian2 D x0 x1 cubic_constant_bound_le_n = -tripleWronskian2 D x0 x1 scaled_C_zero_add_beta_le_C_zero_aux ∧
        tripleWronskian2 D x0 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n =
        tripleWronskian2 D x0 x1 scaled_C_zero_add_beta_le_C_zero_aux ∧
      tripleWronskian2 D x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n =
          -tripleWronskian2 D x0 x1 scaled_C_zero_add_beta_le_C_zero_aux := by
  rw [show cubic_constant_bound_le_n = -(x0 + x1 + scaled_C_zero_add_beta_le_C_zero_aux) by linear_combination h]
  unfold tripleWronskian2
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem reduced_wronskian_scale (h x y z : F) : reducedOcticWronskian D (h * x) (h * y) (h * z) =
    h ^ 6 * reducedOcticWronskian D x y z := by
  unfold reducedOcticWronskian mulDeriv octicSecondDerivFactor
  simp only [deriv_mul2, map_add]
  ring

theorem reduced_wronskian_expand (x y z : F) : reducedOcticWronskian D x y z =
    x ^ 2 * (mulDeriv D y * octicSecondDerivFactor D z) + -(x ^ 2 * (mulDeriv D z * octicSecondDerivFactor D y)) +
        -(y ^ 2 * (mulDeriv D x * octicSecondDerivFactor D z)) +
      y ^ 2 * (mulDeriv D z * octicSecondDerivFactor D x) + z ^ 2 * (mulDeriv D x * octicSecondDerivFactor D y) +
          -(z ^ 2 * (mulDeriv D y * octicSecondDerivFactor D x)) := by
  unfold reducedOcticWronskian; ring

theorem valuation_signed_sum_six_le (u : Valuation F Γ) {M : Γ} (t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both
    all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u hEstimate13 ≤ M) (h4 : u zilber_pink_of_orthogonal_to_both ≤ M) (h5 :
        u all_statements_of_orthogonal_to_both ≤ M) (h6 : u both_finiteness_of_orthogonality ≤ M) :
    u (t1 + -t2 + -hEstimate13 + zilber_pink_of_orthogonal_to_both + all_statements_of_orthogonal_to_both +
        -both_finiteness_of_orthogonality) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u hEstimate13, ← Valuation.map_neg u both_finiteness_of_orthogonality] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) h6

theorem valuation_signed_six_sum_lt (u : Valuation F Γ) {M : Γ} (t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both
    all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u hEstimate13 < M) (h4 : u zilber_pink_of_orthogonal_to_both < M) (h5 :
        u all_statements_of_orthogonal_to_both < M) (h6 : u both_finiteness_of_orthogonality < M) :
    u (t1 + -t2 + -hEstimate13 + zilber_pink_of_orthogonal_to_both + all_statements_of_orthogonal_to_both +
        -both_finiteness_of_orthogonality) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u hEstimate13, ← Valuation.map_neg u both_finiteness_of_orthogonality] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) h6

theorem valuation_octic_wronskian_term_le [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (mulDeriv D q * octicSecondDerivFactor D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (octicSecondDerivFactor D r) ≤ 1 := by
    unfold octicSecondDerivFactor
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := place_nat_cast_eq_one2 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold mulDeriv
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (octicSecondDerivFactor D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem reduced_wronskian_le_of_term_bounds [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (h6 : u z * (u y * u (D y)) ≤ M) : u (reducedOcticWronskian D x y z) ≤ M := by
  rw [reduced_wronskian_expand]
  exact valuation_signed_sum_six_le u _ _ _ _ _ _ ((valuation_octic_wronskian_term_le D hu hreg hx hz).trans h1)
    ((valuation_octic_wronskian_term_le D hu hreg hx hy).trans h2) ((valuation_octic_wronskian_term_le D hu hreg hy hz).trans h3)
    ((valuation_octic_wronskian_term_le D hu hreg hy hx).trans h4) ((valuation_octic_wronskian_term_le D hu hreg hz hy).trans h5)
    ((valuation_octic_wronskian_term_le D hu hreg hz hx).trans h6)

theorem reduced_wronskian_lt_of_term_bounds [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (h6 : u z * (u y * u (D y)) < M) : u (reducedOcticWronskian D x y z) < M := by
  rw [reduced_wronskian_expand]
  exact valuation_signed_six_sum_lt u _ _ _ _ _ _ ((valuation_octic_wronskian_term_le D hu hreg hx hz).trans_lt h1)
    ((valuation_octic_wronskian_term_le D hu hreg hx hy).trans_lt h2) ((valuation_octic_wronskian_term_le D hu hreg hy hz).trans_lt h3)
    ((valuation_octic_wronskian_term_le D hu hreg hy hx).trans_lt h4) ((valuation_octic_wronskian_term_le D hu hreg hz hy).trans_lt h5)
    ((valuation_octic_wronskian_term_le D hu hreg hz hx).trans_lt h6)

theorem mul_lt_one_of_lt_of_le4 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem mul_lt_one_of_le_of_lt2 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact mul_lt_one_of_lt_of_le4 hb ha

theorem wronskian_scale (h x y z : F) : tripleWronskian2 D (h * x) (h * y) (h * z) = h ^ 3 * tripleWronskian2 D x y z := by
  unfold tripleWronskian2
  simp only [deriv_mul2, map_add]
  ring

theorem linear_dependence_of_wronskian_eq_zero (hF : RegularDerivationWithConstantKernel D) {x y z : F} (hx :
    x ≠ 0) (hw : tripleWronskian2 D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have hScale8 : y = x * v1 := by simp only [v1]; field_simp
  have hSplit5 : z = x * v2 := by simp only [v2]; field_simp
  have hWeightAux4 : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := wronskian_scale D x 1 v1 v2
    rw [mul_one, ← hScale8, ← hSplit5, hw] at this
    unfold tripleWronskian2 at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [hScale8, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [deriv_mul2] at e2
      have e3 : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + hWeightAux4 - D (D v1) * e3
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, diff_const_mul, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [hSplit5, hScale8, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  tripleWronskian2 D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem normalized_wronskian_ratio_formula (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    tripleWronskian2 D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * reducedOcticWronskian D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [weighted_octic_wronskian_factor]
  have := reduced_wronskian_scale D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem exists_chart_valuation_eq [CharZero K] {u : Valuation F Γ} (hu : IsGeometricValuation K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (reducedOcticWronskian D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨hWidthBound, two_mul_dist_le_of_geodesics, hMul7⟩ := wronskian_signs_of_four_sum_zero D _ _ _ _ hsum
  have hVal2 : ∀ x y z : Fin 4, (tripleWronskian2 D (U c a x) (U c a y) (U c a z) =
      tripleWronskian2 D (U c a 0) (U c a 1) (U c a 2) ∨ tripleWronskian2 D (U c a x) (U c a y) (U c a z) =
      -tripleWronskian2 D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (reducedOcticWronskian D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have hMulLe15 : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := place_nat_cast_eq_one2 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact place_algebra_map_eq_one hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := normalized_wronskian_ratio_formula D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, hMulLe15, one_mul]
    · rw [show tripleWronskian2 D (U c a 0) (U c a 1) (U c a 2) = -tripleWronskian2 D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, hMulLe15, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, hVal2 1 2 3 (Or.inr hMul7) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, hVal2 0 2 3 (Or.inl two_mul_dist_le_of_geodesics) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, hVal2 0 1 3 (Or.inr hWidthBound) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, hVal2 0 1 2 (Or.inl rfl) (by ring)⟩

theorem two_of_three_mem_pair_of_avoid : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem minor_zero_of_proportional_terms [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : derivativeBracket D a i j = 0 := by
  have := char_zero_of_base_char_zero (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [diff_weighted_eighth_power, diff_const_mul, diff_weighted_eighth_power] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * derivativeBracket D a i j = 0 := by
    unfold derivativeBracket; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem valuation_div_le_one4 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  le_one_of_mul_le_left2 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem valuation_div_lt_one4 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end wronskian_criterion2

theorem wronskian_criterion2 : OcticMinorNonvanishingAndPlaceRegularity := by
  intro K F _ _ _ _ D c a hF hca hsum hoff hUnfold
  have hUSum : ∑ i, wronskian_criterion2.U c a i = 0 := hsum
  have hOffDiag5 : ∀ i j, i ≠ j → wronskian_criterion2.U c a i + wronskian_criterion2.U c a j ≠ 0 := hoff
  have hLabelBound : ∀ i j, i ≠ j → derivativeBracket D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := hUnfold
    exact hpq (wronskian_criterion2.all_minors_zero_of_one_zero D hF c a hca hOffDiag5 hUSum hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have hPlaceBound11 : ∀ u, IsGeometricValuation K u → u (wronskian_criterion2.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hWitness⟩ := wronskian_criterion2.exists_chart_valuation_eq D hu c a hca hUSum m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => wronskian_criterion2.valuation_div_le_one4 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [hWitness]
    exact wronskian_criterion2.reduced_wronskian_le_of_term_bounds D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ hPlaceBound11
  have hGNonneg : wronskian_criterion2.G D c a ≠ 0 := by
    intro h0
    have hw : wronskian_criterion2.tripleWronskian2 D (wronskian_criterion2.U c a 0) (wronskian_criterion2.U c a 1)
        (wronskian_criterion2.U c a 2) = 0 := by
      unfold wronskian_criterion2.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have hU3 : wronskian_criterion2.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases wronskian_criterion2.linear_dependence_of_wronskian_eq_zero D hF hU3 hw with ⟨l, hl⟩ | ⟨k, m, hkm2⟩
    · exact hLabelBound 0 1 (by decide) (wronskian_criterion2.minor_zero_of_proportional_terms D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at hkm2
        exact hLabelBound 1 2 (by decide) (wronskian_criterion2.minor_zero_of_proportional_terms D c a (hca 2).1 (hca 2).2 hkm2)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at hkm2
        exact hLabelBound 0 2 (by decide) (wronskian_criterion2.minor_zero_of_proportional_terms D c a (hca 2).1 (hca 2).2 hkm2)
      obtain ⟨t, -⟩ := wronskian_criterion2.cross_deriv_eq_of_ternary_octic D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold wronskian_criterion2.U at hkm2; simp only [map_mul, map_neg]; linear_combination -hkm2)
      exact hLabelBound 0 1 (by decide) (by unfold derivativeBracket; rw [t, sub_self])
  have hKappaPos : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact hGNonneg hκ
  have hu1 : ∀ u, IsGeometricValuation K u → u (wronskian_criterion2.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact wronskian_criterion2.place_algebra_map_eq_one hu hKappaPos
  refine ⟨hLabelBound, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : n746359 u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have hMapAux4 : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, h6⟩, hWitness⟩ := wronskian_criterion2.exists_chart_valuation_eq D hu c a hca hUSum m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => wronskian_criterion2.valuation_div_le_one4 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact wronskian_criterion2.valuation_div_lt_one4 (hca m).2 hi.1
      · exact wronskian_criterion2.valuation_div_lt_one4 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact wronskian_criterion2.mul_lt_one_of_lt_of_le4 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact wronskian_criterion2.mul_lt_one_of_le_of_lt2 (hb p)
          (wronskian_criterion2.mul_lt_one_of_lt_of_le4 (hs q hq) (hr _ (hb q)))
    have hStrict3 : u (wronskian_criterion2.reducedOcticWronskian D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases wronskian_criterion2.two_of_three_mem_pair_of_avoid x y z m i j h1 h2 h3 h4 h5 h6 hij hMapAux4 hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact wronskian_criterion2.reduced_wronskian_lt_of_term_bounds D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact wronskian_criterion2.reduced_wronskian_lt_of_term_bounds D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact wronskian_criterion2.reduced_wronskian_lt_of_term_bounds D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← hWitness, hu1 u hu] at hStrict3
    exact lt_irrefl _ hStrict3
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hWitness⟩ := wronskian_criterion2.exists_chart_valuation_eq D hu c a hca hUSum m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => wronskian_criterion2.valuation_div_le_one4 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      wronskian_criterion2.mul_lt_one_of_le_of_lt2 (hb p) (wronskian_criterion2.mul_lt_one_of_le_of_lt2 (hb q) (hD _ (hb q)))
    have hStrict3 := wronskian_criterion2.reduced_wronskian_lt_of_term_bounds D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← hWitness, hu1 u hu] at hStrict3
    exact lt_irrefl _ hStrict3

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
