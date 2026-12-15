/- Reading edition
Counts stage factors and combines their polynomial bounds with complementary power
estimates to bound the common denominator and cleared numerators by (g + 2)²⁰.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open Fintype (card)

namespace ClearedNumeratorBound

theorem stage_factor_card_le_cube {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (FactorIndex s r φ) ≤ (g + 2) ^ 3 := by
  simp only [FactorIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem bounded_cleared_numerator_add (hL : PolynomialBoundProperties) (hF : ComplementaryPowerProductBound) (hU : StageFactorPolynomialBound)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : Wiring s r φ} {𝓛 : RationalPolynomialData (Fin s) r}
    (hP : StageParameterHypotheses D W T θ e t g P 𝓛) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded2 b a) : Bounded2 (b + 9 * (g + 2) ^ 7) (scaledPoly P 𝓛 g k a) := by
  have hc : card (FactorIndex s r φ) ≤ (g + 2) ^ 3 :=
    stage_factor_card_le_cube (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (stageFactorPoly P 𝓛) a (weight13 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (FactorIndex s r φ) * (weight13 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (weight13 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have hArith : (g + 2) ^ 3 * (weight13 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [weight13]; ring
  omega

theorem ten_mul_pow_seven_le_pow_twenty (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end ClearedNumeratorBound

open ClearedNumeratorBound in
theorem cleared_numerator_bound : ClearedNumeratorBound := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hAux := ten_mul_pow_seven_le_pow_twenty g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded2 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ SectionInputIndex s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := bounded_cleared_numerator_add hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : scaledPoly P 𝓛 g (fun _ => 0) 1 = exists_shift_large_norm_denominator P 𝓛 g := by
      simp [scaledPoly, exists_shift_large_norm_denominator]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := bounded_cleared_numerator_add hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end ArithmeticCore.FixedDegree2
