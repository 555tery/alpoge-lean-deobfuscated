/- Reading edition
Combines bounds for products and powers of coordinate polynomials to bound each stage
coordinate product by (g + 2)⁴.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta Indices2

namespace StageCoordinateProductBound

variable {σ : Type}

theorem bounded_mono162 (hL : PolynomialBoundProperties) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem bounded_X (hL : PolynomialBoundProperties) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem bounded_mul38 (hL : PolynomialBoundProperties) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem bounded_pow (hL : PolynomialBoundProperties) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, hLProp2, -⟩ := hL σ σ g 0 P 0
  exact hLProp2 hP k

theorem bounded_prod_of_card_le2 {τ : Type} (hL : PolynomialBoundProperties) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, Bounded2 1 (F i)) : Bounded2 n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hLProp, -⟩ := hL σ τ 1 1 0 0
  have h := (hLProp t F hF).2
  rw [mul_one] at h
  exact bounded_mono162 hL ht h

theorem weighted_exponent_sum_le_fourth_power {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end StageCoordinateProductBound

open StageCoordinateProductBound in
theorem stage_coordinate_product_bound : StageCoordinateProductBound := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : Bounded2 (s + r) (∏ l, coord2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    bounded_prod_of_card_le2 hL Finset.univ _ (by simp) fun l _ => bounded_X hL _
  have hd : Bounded2 (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, triangular (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    bounded_prod_of_card_le2 hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [triangular, le_refl, ↓reduceIte]
      exact bounded_X hL _
  unfold stageProductPoly
  exact bounded_mono162 hL (weighted_exponent_sum_le_fourth_power (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (bounded_mul38 hL (bounded_pow hL hc D) (bounded_pow hL hd _))

end ArithmeticCore.FixedDegree2
