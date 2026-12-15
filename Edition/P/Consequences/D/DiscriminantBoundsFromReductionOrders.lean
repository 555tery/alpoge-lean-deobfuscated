/- Reading edition
Derives sixth and ninth power divisibility of Weierstrass discriminants from coefficient
orders and uses p-adic valuations to obtain conditional bounds by reduction type.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] (q : R)

private lemma pow_dvd_mul_of_le_add {x y : R} {a b m : ℕ} (hx : q ^ a ∣ x) (hy : q ^ b ∣ y)
    (h : m ≤ a + b) : q ^ m ∣ x * y :=
  (pow_dvd_pow q h).trans <| by rw [pow_add]; exact mul_dvd_mul hx hy

private lemma pow_dvd_pow_of_le_mul {x : R} {a k m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a * k) :
    q ^ m ∣ x ^ k :=
  (pow_dvd_pow q h).trans <| by rw [pow_mul]; exact pow_dvd_pow_of_dvd hx k

private lemma pow_dvd_of_le {x : R} {a m : ℕ} (hx : q ^ a ∣ x) (h : m ≤ a) : q ^ m ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma pow_dvd_disc_of_b_invariant_orders {W : WeierstrassCurve R} {k₂ k₄ hLiftAux kEight m : ℕ}
    (h₂ : q ^ k₂ ∣ W.b₂) (h₄ : q ^ k₄ ∣ W.b₄) (h₆ : q ^ hLiftAux ∣ W.b₆) (h₈ : q ^ kEight ∣ W.b₈)
    (hSquareEightOrder : m ≤ k₂ * 2 + kEight) (hCubeOrder : m ≤ k₄ * 3) (hSixSquareOrder : m ≤ hLiftAux * 2)
        (hMixedOrder : m ≤ k₂ + k₄ + hLiftAux) :
    q ^ m ∣ W.Δ := by
  have hbTwoSqbEight : q ^ m ∣ W.b₂ ^ 2 * W.b₈ := pow_dvd_mul_of_le_add q (pow_dvd_pow_of_le_mul q h₂ le_rfl) h₈ hSquareEightOrder
  have hbFourCube : q ^ m ∣ W.b₄ ^ 3 := pow_dvd_pow_of_le_mul q h₄ hCubeOrder
  have hbSixSq : q ^ m ∣ W.b₆ ^ 2 := pow_dvd_pow_of_le_mul q h₆ hSixSquareOrder
  have hbTwoFourSix : q ^ m ∣ W.b₂ * W.b₄ * W.b₆ :=
    pow_dvd_mul_of_le_add q (pow_dvd_mul_of_le_add q h₂ h₄ le_rfl) h₆ hMixedOrder
  rw [Δ, neg_mul, mul_assoc 9, mul_assoc 9]
  exact dvd_add (dvd_sub (dvd_sub (dvd_neg.2 hbTwoSqbEight) (hbFourCube.mul_left 8)) (hbSixSq.mul_left 27))
    (hbTwoFourSix.mul_left 9)

private lemma sixth_pow_dvd_disc_of_orders_11223 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 1 ∣ W.a₂) (h₃ : q ^ 2 ∣ W.a₃) (h₄ : q ^ 2 ∣ W.a₄) (h₆ : q ^ 3 ∣ W.a₆) :
    q ^ 6 ∣ W.Δ := by
  refine pow_dvd_disc_of_b_invariant_orders q (k₂ := 1) (k₄ := 2) (hLiftAux := 3) (kEight := 4) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_le_mul q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_le_add q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_le_mul q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add q (pow_dvd_pow_of_le_mul q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_le_add q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_le_add q (pow_dvd_mul_of_le_add q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_le_add q h₂ (pow_dvd_pow_of_le_mul q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_le_mul q h₄ (by norm_num)

private lemma ninth_pow_dvd_disc_of_orders_12335 {W : WeierstrassCurve R} (h₁ : q ^ 1 ∣ W.a₁)
    (h₂ : q ^ 2 ∣ W.a₂) (h₃ : q ^ 3 ∣ W.a₃) (h₄ : q ^ 3 ∣ W.a₄) (h₆ : q ^ 5 ∣ W.a₆) :
    q ^ 9 ∣ W.Δ := by
  refine pow_dvd_disc_of_b_invariant_orders q (k₂ := 2) (k₄ := 3) (hLiftAux := 5) (kEight := 6) ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact dvd_add (pow_dvd_pow_of_le_mul q h₁ (by norm_num)) (h₂.mul_left 4)
  · exact dvd_add (h₄.mul_left 2) (pow_dvd_mul_of_le_add q h₁ h₃ (by norm_num))
  · exact dvd_add (pow_dvd_pow_of_le_mul q h₃ (by norm_num)) (h₆.mul_left 4)
  · rw [b₈, mul_assoc 4]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact pow_dvd_mul_of_le_add q (pow_dvd_pow_of_le_mul q h₁ le_rfl) h₆ (by norm_num)
    · exact (pow_dvd_mul_of_le_add q h₂ h₆ (by norm_num)).mul_left 4
    · exact pow_dvd_mul_of_le_add q (pow_dvd_mul_of_le_add q h₁ h₃ le_rfl) h₄ (by norm_num)
    · exact pow_dvd_mul_of_le_add q h₂ (pow_dvd_pow_of_le_mul q h₃ le_rfl) (by norm_num)
    · exact pow_dvd_pow_of_le_mul q h₄ (by norm_num)

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma HasCuspAtOrigin2.dvd_b4_and_b6 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOrigin2 W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ :=
  ⟨dvd_add (h.2.1.mul_left 2) (h.1.mul_left _),
    dvd_add (dvd_pow h.1 two_ne_zero) (h.2.2.1.mul_left 4)⟩

private lemma HasCoefficientOrders2.mono {W : WeierstrassCurve ℤ_[p]}
    {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ hLiftBase3 : ℕ}
    (h : HasCoefficientOrders2 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : hLiftBase3 ≤ i₆) : HasCoefficientOrders2 W j₁ j₂ j₃ j₄ hLiftBase3 :=
  ⟨pow_dvd_of_le _ h.1 h₁, pow_dvd_of_le _ h.2.1 h₂, pow_dvd_of_le _ h.2.2.1 h₃,
    pow_dvd_of_le _ h.2.2.2.1 h₄, pow_dvd_of_le _ h.2.2.2.2 h₆⟩

private lemma HasCoefficientOrders2.sixth_pow_dvd_discriminant {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 1 2 2 3) : (p : ℤ_[p]) ^ 6 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact sixth_pow_dvd_disc_of_orders_11223 _ h₁ h₂ h₃ h₄ h₆

private lemma HasCoefficientOrders2.ninth_pow_dvd_discriminant {W : WeierstrassCurve ℤ_[p]}
    (h : HasCoefficientOrders2 W 1 2 3 3 5) : (p : ℤ_[p]) ^ 9 ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ninth_pow_dvd_disc_of_orders_12335 _ h₁ h₂ h₃ h₄ h₆

private lemma le_valuation_of_pow_dvd {x : ℤ_[p]} {n : ℕ} (hx : x ≠ 0)
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

theorem discriminant_bound_of_type_i_star : ComponentCountBoundFromStarBounds := by
  intro hStarEq p _ W κ hΔ hκ
  have hWitness {n : ℕ} (h : (p : ℤ_[p]) ^ n ∣ W.Δ) : n ≤ W.Δ.valuation := le_valuation_of_pow_dvd hΔ h
  cases κ with
  | importedTypeI n => exact max_le ((hWitness hκ.1).trans (Nat.le_succ _)) (Nat.le_add_left 1 _)
  | importedTypeII => exact Nat.le_add_left 1 _
  | importedTypeIII =>
    obtain ⟨hc, -, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvd_b4_and_b6
    refine Nat.succ_le_succ (hWitness (pow_dvd_disc_of_b_invariant_orders _ (k₂ := 1) (k₄ := 1) (hLiftAux := 1) (kEight := 0)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | importedTypeIV =>
    obtain ⟨hc, -, h₈, -⟩ := hκ
    obtain ⟨h₄, h₆⟩ := hc.dvd_b4_and_b6
    refine Nat.succ_le_succ (hWitness (pow_dvd_disc_of_b_invariant_orders _ (k₂ := 1) (k₄ := 1) (hLiftAux := 1) (kEight := 3)
      (by simpa using hc.2.2.2) (by simpa using h₄) (by simpa using h₆) h₈
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
  | importedTypeIStar n =>
    cases n with
    | zero =>
      have := hWitness hκ.1.sixth_pow_dvd_discriminant
      change 5 ≤ W.Δ.valuation + 1
      omega
    | succ n =>
      have := hWitness (hStarEq p W (n + 1) (Nat.le_add_left 1 n) hκ.1).1
      change n + 1 + 5 ≤ W.Δ.valuation + 1
      omega
  | importedTypeIVStar =>
    have h : HasCoefficientOrders2 W 1 1 2 2 3 :=
      hκ.1.mono le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    have := hWitness h.sixth_pow_dvd_discriminant
    change 7 ≤ W.Δ.valuation + 1
    omega
  | importedTypeIIIStar =>
    have := hWitness hκ.1.ninth_pow_dvd_discriminant
    change 8 ≤ W.Δ.valuation + 1
    omega
  | importedTypeIIStar =>
    have h : HasCoefficientOrders2 W 1 2 3 3 5 := hκ.1.mono le_rfl le_rfl le_rfl (by norm_num) le_rfl
    have := hWitness h.ninth_pow_dvd_discriminant
    change 9 ≤ W.Δ.valuation + 1
    omega

end ArithmeticResults.ConductorCount2
