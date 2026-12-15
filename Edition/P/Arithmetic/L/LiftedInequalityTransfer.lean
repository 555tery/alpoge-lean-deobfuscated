/- Reading edition
Combines arithmetic growth comparisons and real-number rescaling inequalities to derive
both lifted inequality bounds from the height and auxiliary bound hypotheses.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open NumberField Height MvPolynomial Module

namespace TangentAndPlaneCurveHeightReduction

theorem log_abs_discr_nonneg34 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem block_radical_nonneg {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ blockRadical β Λ x := by
  unfold blockRadical
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem poly_deg_bound_mono {q m m' : ℕ} (h : m ≤ m') : homogeneousHeightErrorFactor q m ≤ homogeneousHeightErrorFactor q m' := by
  unfold homogeneousHeightErrorFactor nullstellensatzDegreeBound
  gcongr

theorem iterated_term_le_lifted_bound (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) ≤ liftedBound e n := by
  unfold liftedBound
  omega

theorem cubic_term_le_lifted_bound (e : ℕ → ℕ) (n : ℕ) : expandedSystemSize n + 1 + 8 * (n + 1) ^ 3 ≤ liftedBound e n := by
  unfold liftedBound
  omega

theorem ternary_term_le_lifted_bound (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    expandedSystemSize n + 1 + homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) ≤ liftedBound e n := by
  have h : homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) ≤ homogeneousHeightErrorFactor 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (poly_deg_bound_mono (by omega)) (by omega)
  unfold liftedBound
  omega

theorem sub_mul_le_add_of_scaled_ineq {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem mul_le_mul_of_product_bound {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem lift_first_inequality (hS : tangentFormMinorLowerBound) (baseProp : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : pointOrTangentHeightBound baseProp 𝒟 e B C) : tangentFormHeightBound baseProp 𝒟 (liftedBound e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have hRhoPos : 0 ≤ coeffHeight2 ρ := logHeight_nonneg _
  have hSigma : 0 ≤ coeffHeight2 s.σ := logHeight_nonneg _
  have hP := block_radical_nonneg (fun _ : τ => ()) Λ z
  have hD := log_abs_discr_nonneg34 F
  have hdNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have hCNonneg : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkm2 : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have hPos12 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have hU3 : (0 : ℝ) ≤ (expandedSystemSize n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, homogeneous_eq_span_variable_pow⟩
  · have hS1 : ((n : ℝ) + 1) * (isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) : ℝ) ≤ liftedBound e n := by
      exact_mod_cast iterated_term_le_lifted_bound e n
    have := mul_le_mul_of_product_bound (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) hnNonneg h0 hI (add_nonneg hRhoPos hdNonneg)
      (Y := coeffHeight2 ρ + coeffHeight2 s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have hqLower : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((expandedSystemSize n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ liftedBound e n := by
      exact_mod_cast cubic_term_le_lifted_bound e n
    have key := sub_mul_le_add_of_scaled_ineq (r := (s.k / s.m : ℝ)) (c := coeffHeight2 s.σ) hqLower hm1 h0
      (R := ((expandedSystemSize n : ℝ) + 1) * coeffHeight2 ρ + blockRadical (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg hU3 zero_le_one) hRhoPos; have := mul_nonneg hn3 hdNonneg; linarith) hSigma hPos12 (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((expandedSystemSize n : ℝ) + 1) * coeffHeight2 ρ ≤ liftedBound e n * coeffHeight2 ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hRhoPos
    have a2 : coeffHeight2 s.σ ≤ liftedBound e n * coeffHeight2 s.σ :=
      le_mul_of_one_le_left hSigma (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ liftedBound e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) hdNonneg
    linarith

theorem lift_second_inequality (hCardIter : planeCurveMinorLowerBound) (baseProp : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : pointOrTangentHeightBound baseProp 𝒟 e B C) : planeCurveHeightBound2 baseProp 𝒟 (liftedBound e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG hOff2 hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have hGNonneg : 0 ≤ coeffHeight2 (fun _ : Unit => G) := logHeight_nonneg _
  have hP := block_radical_nonneg (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := log_abs_discr_nonneg34 F
  have hdNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have hCNonneg : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hNatCast : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hLambdaBound10 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hPos12 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, homogeneous_eq_span_variable_pow⟩
  · have hS1 : ((n : ℝ) + 1) * (isolatedPointHeightFactor (iteratedTagCoordMap e (expandedSystemSize n) (expandedSystemSize n)) : ℝ) ≤ liftedBound e n := by
      exact_mod_cast iterated_term_le_lifted_bound e n
    have := mul_le_mul_of_product_bound (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) hnNonneg h0 hI (add_nonneg hGNonneg hdNonneg)
      (Y := coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨hqLower, hHL⟩ := hCardIter N F Λ G z q y hG hOff2 hΛ hz hq hy hli
    have hQPos3 : (q : ℝ) = 1 := by exact_mod_cast hqLower
    rw [hQPos3] at homogeneous_eq_span_variable_pow
    have hK : (((expandedSystemSize n + 1 + homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ liftedBound e n := by
      exact_mod_cast ternary_term_le_lifted_bound e hN
    push_cast at hK hHL
    have a1 : ((expandedSystemSize n : ℝ) + 1 + (homogeneousHeightErrorFactor 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) ≤
        liftedBound e n * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg hGNonneg hdNonneg)
    have a2 : (0 : ℝ) ≤ ((expandedSystemSize n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hdNonneg
    linarith

end TangentAndPlaneCurveHeightReduction

theorem combine_lifted_inequalities : TangentAndPlaneCurveHeightReduction := fun hS hCardIter baseProp 𝒟 e B C hL =>
  ⟨TangentAndPlaneCurveHeightReduction.lift_first_inequality hS baseProp 𝒟 e B C hL, TangentAndPlaneCurveHeightReduction.lift_second_inequality hCardIter baseProp 𝒟 e B C hL⟩

end ArithmeticCore.WeightedCopyFamily
