/- Reading edition
Computes discriminant valuations and proves p divides c4 for the seven additive Tate types
outside the positive Iₙ* family when p ≥ 5.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma pow_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma valuation_eq_of_exact_pow_dvd2 {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x)
    (h' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) : x.valuation = k := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h' (dvd_zero _)
  rw [pow_dvd_iff_le_valuation hx] at h h'
  omega

private lemma is_unit_of_not_dvd {c : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ c) : IsUnit c := by
  by_contra hc
  exact h ((PadicInt.norm_lt_one_iff_dvd c).mp (PadicInt.not_isUnit_iff.mp hc))

private lemma two_pow_mul_three_pow_isUnit (hp : 5 ≤ p) (a b : ℕ) :
    IsUnit ((2 : ℤ_[p]) ^ a * 3 ^ b) := by
  refine is_unit_of_not_dvd fun h => ?_
  have h' : (p : ℤ_[p]) ^ 1 ∣ ((2 ^ a * 3 ^ b : ℤ) : ℤ_[p]) := by simpa using h
  rw [PadicInt.pow_p_dvd_int_iff, pow_one] at h'
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast h'
  rcases hpr.dvd_mul.mp hdvd with h₂ | h₃
  · have := Nat.le_of_dvd two_pos (hpr.dvd_of_dvd_pow h₂)
    omega
  · have := Nat.le_of_dvd three_pos (hpr.dvd_of_dvd_pow h₃)
    omega

private lemma isUnit_of_eq_two_pow_mul_three_pow (hp : 5 ≤ p) {c : ℤ_[p]} (a b : ℕ) (h : c = 2 ^ a * 3 ^ b) :
    IsUnit c :=
  h ▸ two_pow_mul_three_pow_isUnit hp a b

private lemma pow_add_dvd_mul2 {x y : ℤ_[p]} {a b : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) : (p : ℤ_[p]) ^ (a + b) ∣ x * y :=
  pow_add (p : ℤ_[p]) a b ▸ mul_dvd_mul hx hy

private lemma pow_mul_dvd_pow2 {x : ℤ_[p]} {a : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * a) ∣ x ^ m := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd hx m

private lemma pow_dvd_of_le2 {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ a) :
    (p : ℤ_[p]) ^ n ∣ x :=
  (pow_dvd_pow _ hn).trans hx

private lemma pow_not_dvd_add_of_not_dvd_of_dvd {x y : ℤ_[p]} {n : ℕ} (hx : ¬ (p : ℤ_[p]) ^ n ∣ x)
    (hy : (p : ℤ_[p]) ^ n ∣ y) : ¬ (p : ℤ_[p]) ^ n ∣ x + y :=
  fun h => hx ((dvd_add_left hy).mp h)

private lemma valuation_add_of_exact_pow_dvd {x y : ℤ_[p]} {k : ℕ} (hx : (p : ℤ_[p]) ^ k ∣ x)
    (hx' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x) (hy : (p : ℤ_[p]) ^ (k + 1) ∣ y) :
    (x + y).valuation = k :=
  valuation_eq_of_exact_pow_dvd2 (dvd_add hx (pow_dvd_of_le2 hy k.le_succ)) (pow_not_dvd_add_of_not_dvd_of_dvd hx' hy)

private lemma exact_pow_dvd_unit_mul_pow {b c : ℤ_[p]} {j : ℕ} (hc : IsUnit c)
    (hb : (p : ℤ_[p]) ^ j ∣ b) (hb' : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ b) (m : ℕ) :
    (p : ℤ_[p]) ^ (m * j) ∣ c * b ^ m ∧ ¬ (p : ℤ_[p]) ^ (m * j + 1) ∣ c * b ^ m := by
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  refine ⟨dvd_mul_of_dvd_right (pow_mul_dvd_pow2 hb m) c, ?_⟩
  rw [hc.dvd_mul_left, pow_dvd_iff_le_valuation (pow_ne_zero m hBNeZero), PadicInt.valuation_pow,
    valuation_eq_of_exact_pow_dvd2 hb hb']
  omega

section MainSection

variable {W : WeierstrassCurve ℤ_[p]} {i₁ i₂ i₃ i₄ i₆ n : ℕ}

private lemma pow_dvd_b_two_of_coefficient_orders (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (h₁ : n ≤ 2 * i₁)
    (h₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  obtain ⟨ha₁, ha₂, -, -, -⟩ := h
  rw [b₂]
  exact dvd_add (pow_dvd_of_le2 (pow_mul_dvd_pow2 ha₁ 2) h₁)
    (dvd_mul_of_dvd_right (pow_dvd_of_le2 ha₂ h₂) 4)

private lemma pow_dvd_b_four_of_coefficient_orders (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (h₄ : n ≤ i₄)
    (h₁₃ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  obtain ⟨ha₁, -, ha₃, haFour, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_of_le2 haFour h₄) 2)
    (pow_dvd_of_le2 (pow_add_dvd_mul2 ha₁ ha₃) h₁₃)

private lemma pow_dvd_b_six_of_coefficient_orders (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (h₃ : n ≤ 2 * i₃)
    (h₆ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  obtain ⟨-, -, ha₃, -, haSix⟩ := h
  rw [b₆]
  exact dvd_add (pow_dvd_of_le2 (pow_mul_dvd_pow2 ha₃ 2) h₃)
    (dvd_mul_of_dvd_right (pow_dvd_of_le2 haSix h₆) 4)

private lemma pow_dvd_b_eight_of_coefficient_orders (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (hOneOneSix : n ≤ 2 * i₁ + i₆)
    (hTwoSix : n ≤ i₂ + i₆) (hOneThreeFour : n ≤ i₁ + i₃ + i₄) (h₂₃ : n ≤ i₂ + 2 * i₃) (h₄ : n ≤ 2 * i₄) :
    (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  obtain ⟨ha₁, ha₂, ha₃, haFour, haSix⟩ := h
  rw [b₈, mul_assoc 4]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_mul_dvd_pow2 ha₁ 2) haSix) hOneOneSix
  · exact dvd_mul_of_dvd_right (pow_dvd_of_le2 (pow_add_dvd_mul2 ha₂ haSix) hTwoSix) 4
  · exact pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_add_dvd_mul2 ha₁ ha₃) haFour) hOneThreeFour
  · exact pow_dvd_of_le2 (pow_add_dvd_mul2 ha₂ (pow_mul_dvd_pow2 ha₃ 2)) h₂₃
  · exact pow_dvd_of_le2 (pow_mul_dvd_pow2 haFour 2) h₄

private lemma dvd_c_four_of_pow_dvd_b_two_b_four {e f : ℕ} (h₂ : (p : ℤ_[p]) ^ (e + 1) ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ (f + 1) ∣ W.b₄) : (p : ℤ_[p]) ∣ W.c₄ := by
  rw [c₄]
  exact dvd_sub (dvd_pow ((dvd_pow_self _ e.succ_ne_zero).trans h₂) two_ne_zero)
    (dvd_mul_of_dvd_right ((dvd_pow_self _ f.succ_ne_zero).trans h₄) 24)

private lemma HasCuspAtOrigin2.coefficient_orders (h : HasCuspAtOrigin2 W) :
    HasCoefficientOrders2 W 0 0 1 1 1 := by
  obtain ⟨h₃, h₄, h₆, -⟩ := h
  simp only [HasCoefficientOrders2, pow_zero, one_dvd, pow_one, true_and]
  exact ⟨h₃, h₄, h₆⟩

end MainSection

section Discriminant

variable {W : WeierstrassCurve ℤ_[p]}

private lemma disc_valuation_of_b6_dominant (hp : 5 ≤ p) {j e₂ e₄ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₆ : (p : ℤ_[p]) ^ j ∣ W.b₆) (hSix3 : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₆)
    (hbTwoSqbEight : 2 * j + 1 ≤ 2 * e₂ + e₈) (hFourthTerm2 : 2 * j + 1 ≤ 3 * e₄) (h₂₄ : 2 * j + 1 ≤ e₂ + e₄ + j) :
    W.Δ.valuation = 2 * j := by
  have hu : IsUnit (-27 : ℤ_[p]) := (isUnit_of_eq_two_pow_mul_three_pow hp 0 3 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := exact_pow_dvd_unit_mul_pow hu h₆ hSix3 2
  have hΔ : W.Δ = -27 * W.b₆ ^ 2 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_of_exact_pow_dvd hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_add_dvd_mul2 h₂ h₄) h₆) h₂₄) 9
  · exact pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_mul_dvd_pow2 h₂ 2) h₈) hbTwoSqbEight
  · exact dvd_mul_of_dvd_right (pow_dvd_of_le2 (pow_mul_dvd_pow2 h₄ 3) hFourthTerm2) 8

private lemma disc_valuation_of_b4_dominant (hp : 5 ≤ p) {j e₂ e₆ e₈ : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆) (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (h₄ : (p : ℤ_[p]) ^ j ∣ W.b₄) (hIterLin : ¬ (p : ℤ_[p]) ^ (j + 1) ∣ W.b₄)
    (hbTwoSqbEight : 3 * j + 1 ≤ 2 * e₂ + e₈) (hbSixSq : 3 * j + 1 ≤ 2 * e₆) (hTwoSix : 3 * j + 1 ≤ e₂ + j + e₆) :
    W.Δ.valuation = 3 * j := by
  have hu : IsUnit (-8 : ℤ_[p]) := (isUnit_of_eq_two_pow_mul_three_pow hp 3 0 (by norm_num)).neg
  obtain ⟨hx, hx'⟩ := exact_pow_dvd_unit_mul_pow hu h₄ hIterLin 3
  have hΔ : W.Δ = -8 * W.b₄ ^ 3 +
      (9 * (W.b₂ * W.b₄ * W.b₆) - W.b₂ ^ 2 * W.b₈ - 27 * W.b₆ ^ 2) := by
    rw [Δ]
    ring
  rw [hΔ]
  refine valuation_add_of_exact_pow_dvd hx hx' (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_add_dvd_mul2 h₂ h₄) h₆) hTwoSix) 9
  · exact pow_dvd_of_le2 (pow_add_dvd_mul2 (pow_mul_dvd_pow2 h₂ 2) h₈) hbTwoSqbEight
  · exact dvd_mul_of_dvd_right (pow_dvd_of_le2 (pow_mul_dvd_pow2 h₆ 2) hbSixSq) 27

end Discriminant

private lemma sq_dvd_of_cube_dvd_sq3 {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 3 ∣ x ^ 2) :
    (p : ℤ_[p]) ^ 2 ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [pow_dvd_iff_le_valuation (pow_ne_zero 2 hx), PadicInt.valuation_pow] at h
  rw [pow_dvd_iff_le_valuation hx]
  omega

section Symbols

variable {W : WeierstrassCurve ℤ_[p]}

private lemma type_ii_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeII) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 2 := by
  obtain ⟨hc, haSix⟩ := hW
  have h := hc.coefficient_orders
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have hB4 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB6_2 : (p : ℤ_[p]) ^ 1 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hbEight : (p : ℤ_[p]) ^ 1 ∣ W.b₈ :=
    pow_dvd_b_eight_of_coefficient_orders h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbSix : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine pow_not_dvd_add_of_not_dvd_of_dvd ?_ (pow_mul_dvd_pow2 h.2.2.1 2)
    rwa [(isUnit_of_eq_two_pow_mul_three_pow hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b6_dominant hp (j := 1) hb₂ hB4 hbEight hB6_2 hbSix
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma type_iii_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeIII) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 3 := by
  obtain ⟨hc, haSix, hbEight2⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, haFour, -⟩ := hc.coefficient_orders
  have h : HasCoefficientOrders2 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, haFour, haSix⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have hB4 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB6_2 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hbEight : (p : ℤ_[p]) ^ 2 ∣ W.b₈ :=
    pow_dvd_b_eight_of_coefficient_orders h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbFour : ¬ (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    intro h₄
    apply hbEight2
    rw [← (isUnit_of_eq_two_pow_mul_three_pow hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left, b_relation]
    exact dvd_sub (pow_add_dvd_mul2 hb₂ hB6_2) (pow_dvd_of_le2 (pow_mul_dvd_pow2 h₄ 2) (by norm_num))
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b4_dominant hp (j := 1) hb₂ hB6_2 hbEight hB4 hbFour
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma type_iv_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeIV) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 4 := by
  obtain ⟨hc, haSix, hbEight, hbSix⟩ := hW
  obtain ⟨ha₁, ha₂, ha₃, haFour, -⟩ := hc.coefficient_orders
  have h : HasCoefficientOrders2 W 0 0 1 1 2 := ⟨ha₁, ha₂, ha₃, haFour, haSix⟩
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [pow_one]
    exact hc.2.2.2
  have hB6_2 : (p : ℤ_[p]) ^ 2 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB4 : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
    refine sq_dvd_of_cube_dvd_sq3 ?_
    rw [show W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ by linear_combination W.b_relation]
    exact dvd_sub (pow_add_dvd_mul2 hb₂ hB6_2) (dvd_mul_of_dvd_right hbEight 4)
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b6_dominant hp (j := 2) hb₂ hB4 hbEight hB6_2 hbSix
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma type_i_zero_star_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W (.importedTypeIStar 0)) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 6 := by
  obtain ⟨h, hd⟩ := hW
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := id h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := pow_dvd_b_two_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB4 : (p : ℤ_[p]) ^ 1 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hcd : (p : ℤ_[p]) ^ 6 ∣ cubicDisc2 W :=
    ⟨c₂ ^ 2 * c₄ ^ 2 - 4 * c₄ ^ 3 - 4 * c₂ ^ 3 * c₆ + 18 * c₂ * c₄ * c₆ - 27 * c₆ ^ 2, by
      rw [cubicDisc2, h₂, h₄, h₆]
      ring⟩
  have hRest : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * cubicDisc2 W :=
    ⟨-c₁ ^ 6 * c₆ * p ^ 2 + c₁ ^ 5 * c₃ * c₄ * p ^ 2 - c₁ ^ 4 * c₂ * c₃ ^ 2 * p ^ 2
      - 12 * c₁ ^ 4 * c₂ * c₆ * p + c₁ ^ 4 * c₄ ^ 2 * p + 8 * c₁ ^ 3 * c₂ * c₃ * c₄ * p
      + c₁ ^ 3 * c₃ ^ 3 * p ^ 2 + 36 * c₁ ^ 3 * c₃ * c₆ * p - 8 * c₁ ^ 2 * c₂ ^ 2 * c₃ ^ 2 * p
      - 48 * c₁ ^ 2 * c₂ ^ 2 * c₆ + 8 * c₁ ^ 2 * c₂ * c₄ ^ 2 - 30 * c₁ ^ 2 * c₃ ^ 2 * c₄ * p
      + 72 * c₁ ^ 2 * c₄ * c₆ + 16 * c₁ * c₂ ^ 2 * c₃ * c₄ + 36 * c₁ * c₂ * c₃ ^ 3 * p
      + 144 * c₁ * c₂ * c₃ * c₆ - 96 * c₁ * c₃ * c₄ ^ 2 - 16 * c₂ ^ 3 * c₃ ^ 2
      + 72 * c₂ * c₃ ^ 2 * c₄ - 27 * c₃ ^ 4 * p - 216 * c₃ ^ 2 * c₆, by
      rw [Δ, b₂, b₄, b₆, b₈, cubicDisc2, h₁, h₂, h₃, h₄, h₆]
      ring⟩
  obtain ⟨hx, hx'⟩ := exact_pow_dvd_unit_mul_pow (isUnit_of_eq_two_pow_mul_three_pow hp 4 0 (by norm_num) : IsUnit (16 : ℤ_[p]))
    hcd hd 1
  rw [one_mul, pow_one] at hx hx'
  rw [← add_sub_cancel (16 * cubicDisc2 W) W.Δ]
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, valuation_add_of_exact_pow_dvd hx hx' hRest⟩

private lemma type_iv_star_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeIVStar) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 8 := by
  obtain ⟨h, hbSix⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := pow_dvd_b_two_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB4 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB6_2 : (p : ℤ_[p]) ^ 4 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hbEight : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    pow_dvd_b_eight_of_coefficient_orders h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b6_dominant hp (j := 4) hb₂ hB4 hbEight hB6_2 hbSix
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma type_iii_star_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeIIIStar) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 9 := by
  obtain ⟨h, hTypeExtra⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := pow_dvd_b_two_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB4 : (p : ℤ_[p]) ^ 3 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB6_2 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hbEight : (p : ℤ_[p]) ^ 6 ∣ W.b₈ :=
    pow_dvd_b_eight_of_coefficient_orders h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbFour : ¬ (p : ℤ_[p]) ^ 4 ∣ W.b₄ := by
    rw [b₄]
    refine pow_not_dvd_add_of_not_dvd_of_dvd ?_ (pow_add_dvd_mul2 h.1 h.2.2.1)
    rwa [(isUnit_of_eq_two_pow_mul_three_pow hp 1 0 (by norm_num) : IsUnit (2 : ℤ_[p])).dvd_mul_left]
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b4_dominant hp (j := 3) hb₂ hB6_2 hbEight hB4 hbFour
    (by norm_num) (by norm_num) (by norm_num)⟩

private lemma type_ii_star_invariants (hp : 5 ≤ p) (hW : IsTateForm2 W .importedTypeIIStar) :
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = 10 := by
  obtain ⟨h, hStarExtra⟩ := hW
  have hb₂ : (p : ℤ_[p]) ^ 2 ∣ W.b₂ := pow_dvd_b_two_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB4 : (p : ℤ_[p]) ^ 4 ∣ W.b₄ := pow_dvd_b_four_of_coefficient_orders h (by norm_num) (by norm_num)
  have hB6_2 : (p : ℤ_[p]) ^ 5 ∣ W.b₆ := pow_dvd_b_six_of_coefficient_orders h (by norm_num) (by norm_num)
  have hbEight : (p : ℤ_[p]) ^ 7 ∣ W.b₈ :=
    pow_dvd_b_eight_of_coefficient_orders h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbSix : ¬ (p : ℤ_[p]) ^ 6 ∣ W.b₆ := by
    rw [b₆, add_comm]
    refine pow_not_dvd_add_of_not_dvd_of_dvd ?_ (pow_mul_dvd_pow2 h.2.2.1 2)
    rwa [(isUnit_of_eq_two_pow_mul_three_pow hp 2 0 (by norm_num) : IsUnit (4 : ℤ_[p])).dvd_mul_left]
  exact ⟨dvd_c_four_of_pow_dvd_b_two_b_four hb₂ hB4, disc_valuation_of_b6_dominant hp (j := 5) hb₂ hB4 hbEight hB6_2 hbSix
    (by norm_num) (by norm_num) (by norm_num)⟩

end Symbols

theorem exceptional_additive_invariants : ExceptionalAdditiveInvariants := by
  intro p _ hp W κ hI hMinimal8 _ hW
  cases κ with
  | importedTypeI n => exact absurd rfl (hI n)
  | importedTypeII => exact type_ii_invariants hp hW
  | importedTypeIII => exact type_iii_invariants hp hW
  | importedTypeIV => exact type_iv_invariants hp hW
  | importedTypeIStar n =>
    cases n with
    | zero => exact type_i_zero_star_invariants hp hW
    | succ n => exact absurd rfl (hMinimal8 n)
  | importedTypeIVStar => exact type_iv_star_invariants hp hW
  | importedTypeIIIStar => exact type_iii_star_invariants hp hW
  | importedTypeIIStar => exact type_ii_star_invariants hp hW

end ArithmeticResults.ConductorCount2
