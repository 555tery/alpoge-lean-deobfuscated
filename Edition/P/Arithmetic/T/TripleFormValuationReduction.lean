/- Reading edition
Combines identities for the normalized half-symbol and quadratic triple form with
valuation estimates to derive a reduction under the assumed local bounds.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace triple_form_valuation_reduction

def wronskianHalf {F : Type} [Field F] (δ DomainSizeBound : F → F) (g h : F) : F :=
  (δ g * DomainSizeBound h - δ h * DomainSizeBound g) / (g * h) / 2

def expandedTripleForm {F : Type} [Field F] (δ q DomainSizeBound : F → F) (g h : F) : F :=
  wronskianHalf δ DomainSizeBound g h ^ 2 + q g / g ^ 2 * (DomainSizeBound h / h) ^ 2 + q h / h ^ 2 * (DomainSizeBound g / g) ^ 2 +
    DomainSizeBound g / g * (DomainSizeBound h / h)

lemma tripleForm_eq_expanded {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = expandedTripleForm δ q D g h := rfl

lemma half_symbol_eq_normalized_det {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = wronskianHalf δ D g h := rfl

lemma tripleForm_expansion_identity {F : Type} [Field F] (δ q DomainSizeBound : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : DomainSizeBound z = -(DomainSizeBound x0 + DomainSizeBound x1)) (hUpperBound2 : DomainSizeBound (-1) =
        0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * expandedTripleForm δ q DomainSizeBound x0 z + x1 ^ 2 * expandedTripleForm δ q DomainSizeBound x1 z -
        x0 * x1 * (DomainSizeBound z / z) * ((DomainSizeBound x0 / x0 - DomainSizeBound x1 / x1) + DomainSizeBound z / z) =
      -((DomainSizeBound z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (DomainSizeBound z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (DomainSizeBound z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (expandedTripleForm δ q DomainSizeBound (-1) z - (DomainSizeBound z / z) ^ 2)
      - 2 * (x0 * wronskianHalf δ DomainSizeBound x0 z * (x1 * wronskianHalf δ DomainSizeBound x1 z) + x0 *
          wronskianHalf δ DomainSizeBound x0 z * (-1 * wronskianHalf δ DomainSizeBound (-1) z)
          + x1 * wronskianHalf δ DomainSizeBound x1 z * (-1 * wronskianHalf δ DomainSizeBound (-1) z)
          - (DomainSizeBound z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * DomainSizeBound x0 * DomainSizeBound x1 + (DomainSizeBound z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + DomainSizeBound z / z * x1 * DomainSizeBound x0) := by
  rw [hq, hδ]
  simp only [expandedTripleForm, wronskianHalf, hD, hUpperBound2]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma weighted_half_symbol_sum {F : Type} [Field F] (δ DomainSizeBound : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : DomainSizeBound c = -(DomainSizeBound a + DomainSizeBound b)) :
    b * wronskianHalf δ DomainSizeBound b c + a * wronskianHalf δ DomainSizeBound a c = DomainSizeBound c /
        c * ((δ a + δ b + δ c) / 2) := by
  simp only [wronskianHalf]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ DomainSizeBound : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hEvalNe : DomainSizeBound (-a) = -DomainSizeBound a) (hDAux2 : DomainSizeBound (-c) = -DomainSizeBound c) :
    U * (-a * wronskianHalf δ DomainSizeBound (-a) (-c)) = -(U * a * wronskianHalf δ DomainSizeBound a c
      - (δ (-a) + δ a) / 2 * (U * (DomainSizeBound c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (DomainSizeBound a / a))) := by
  simp only [wronskianHalf, hEvalNe, hDAux2]
  field_simp
  ring

lemma half_symbol_neg_one_neg {F : Type} [Field F] (δ DomainSizeBound : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (hUpperBound2 : DomainSizeBound (-1) = 0) (hDAux2 : DomainSizeBound (-c) = -DomainSizeBound c) :
    U * (-1 * wronskianHalf δ DomainSizeBound (-1) (-c)) = δ (-1) / 2 * (U * (DomainSizeBound c / c)) := by
  simp only [wronskianHalf, hUpperBound2, hDAux2]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma val_div_le_of_le_mul {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma valuation_mul_le_of_le_one2 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma valuation_mul_mul_le_sq {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma tripleForm_expansion_valuation_le (U ω A1 A2 hHost E2 hyPos one_le_y hCubeAux e1 e2 e3 posDef2 d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * hyPos) ≤ R) (hy1 : w (U * one_le_y) ≤ R) (hCubeBound3 : w (U * hCubeAux) ≤ R)
    (hdNonneg : w (U * d0) ≤ R) (hBasicBound : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (hESq : w e2 ≤ 1)
    (hSmallE : w e3 ≤ 1) (hQ : w posDef2 ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (hAuxBound3 : w hHost ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * hHost - E2 -
      2 * (hyPos * one_le_y + hyPos * hCubeAux + one_le_y * hCubeAux - ω ^ 2 * (e1 * e2 + e1 * e3 + e2 * e3) + posDef2 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * hHost - E2 -
      2 * (hyPos * one_le_y + hyPos * hCubeAux + one_le_y * hCubeAux - ω ^ 2 * (e1 * e2 + e1 * e3 + e2 * e3) + posDef2 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * hHost - U ^ 2 * E2 -
      2 * ((U * hyPos) * (U * one_le_y) * 1 + (U * hyPos) * (U * hCubeAux) * 1 + (U * one_le_y) * (U * hCubeAux) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3 + e2 * e3) + (U * d0) * (U * d1) * posDef2
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have hEPrime : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * e3 + e2 * e3) ≤ 1 :=
    w.map_add_le (w.map_add_le (valuation_mul_le_of_le_one2 w he1 hESq) (valuation_mul_le_of_le_one2 w he1 hSmallE))
        (valuation_mul_le_of_le_one2 w hESq hSmallE)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (valuation_mul_le_of_le_one2 w hx0 hx1) (valuation_mul_le_of_le_one2 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * hyPos) * (U * one_le_y) * 1 + (U * hyPos) * (U * hCubeAux) * 1 + (U * one_le_y) * (U * hCubeAux) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3 + e2 * e3) + (U * d0) * (U * d1) * posDef2
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (valuation_mul_mul_le_sq w hy0 hy1 h1) (valuation_mul_mul_le_sq w hy0 hCubeBound3 h1))
          (valuation_mul_mul_le_sq w hy1 hCubeBound3 h1)) (valuation_mul_mul_le_sq w hω hω hee))
      (valuation_mul_mul_le_sq w hdNonneg hBasicBound hQ)) (valuation_mul_mul_le_sq w hω hω hxx))
          (valuation_mul_mul_le_sq w hω hdNonneg hx1)
  have hTwoS : w (2 * ((U * hyPos) * (U * one_le_y) * 1 + (U * hyPos) * (U * hCubeAux) * 1 + (U * one_le_y) * (U * hCubeAux) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3 + e2 * e3) + (U * d0) * (U * d1) * posDef2
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA hHost hAuxBound3)) hEPrime) hTwoS

end

end triple_form_valuation_reduction

theorem triple_form_valuation_reduction : WeightedBoundsFromQuadraticSymbol := by
  intro hL K F _ _ _ _ _ D u hs w δ q hWeightAux4 hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (quadraticSymbol D δ q (-1) h - logDeriv2 D h ^ 2) ≤ w 2 * w (logDeriv2 D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q hWeightAux4 hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have hAddDefect : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have hLeibnizDefect : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have hDeltaNonneg : δ 0 = 0 := by
    have h := hLeibnizDefect 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := hLeibnizDefect 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have hSmall9 : w (δ (-1)) ≤ w 2 := by
    have h := hAddDefect 1 (-1)
    rw [add_neg_cancel, hDeltaNonneg, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have hqPos2 : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := hLeibnizDefect (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right hSmall9 _
      _ = w 2 * w g := mul_comm _ _
  have hUnitBound4 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := hAddDefect g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => triple_form_valuation_reduction.val_div_le_of_le_mul w h2 (by rw [mul_one]; exact hUnitBound4 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have hUpperBound2 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hSumBound7 : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have huAux6 : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only
      [auxiliaryExpression, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have hSumEstimate3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hNormAux2 : auxiliaryExpression D δ q (u ∘ swap 0 1) = quadraticSymbol D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [auxiliaryExpression, Function.comp_apply, swap_apply_right, s2, hSumEstimate3, neg_div]
  have huZeroOne : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [huAux6, hNormAux2, show sumLogDerivRatios D u = logDeriv2 D (u 0 / u 1) + logDeriv2 D (u 2 / u 3) from rfl, huZeroOne]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := triple_form_valuation_reduction.val_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := triple_form_valuation_reduction.val_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := triple_form_valuation_reduction.val_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have hDSum : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, hUpperBound2] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have hBallMem : w (u 3 * a * triple_form_valuation_reduction.wronskianHalf δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * logDeriv2 D c)) := by
    calc w (u 3 * a * triple_form_valuation_reduction.wronskianHalf δ D a c) = w (u 3 * a) * w (halfSymbol D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * triple_form_valuation_reduction.wronskianHalf δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * logDeriv2 D c)) := by
    calc w (u 3 * b * triple_form_valuation_reduction.wronskianHalf δ D b c) = w (u 3 * b) * w (halfSymbol D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hTermBound7 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * logDeriv2 D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (logDeriv2 D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hSwapDiff02Bound : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * logDeriv2 D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (logDeriv2 D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hRInvariant : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * logDeriv2 D c)) := le_max_right _ _
  have hMuUpper : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    triple_form_valuation_reduction.val_div_le_of_le_mul w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have hSpan5 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    triple_form_valuation_reduction.val_div_le_of_le_mul w hg
        (by rw [mul_one]; exact triple_form_valuation_reduction.val_div_le_of_le_mul w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have k1_2 : u 3 * b * halfSymbol D δ b c + u 3 * a * halfSymbol D δ a c =
        u 3 * logDeriv2 D c * ((δ a + δ b + δ c) / 2) := by
      rw [triple_form_valuation_reduction.half_symbol_eq_normalized_det,
          triple_form_valuation_reduction.half_symbol_eq_normalized_det, mul_assoc, mul_assoc, ← mul_add,
        triple_form_valuation_reduction.weighted_half_symbol_sum δ D a b c h2 ha hb hc hDSum]
      simp only [logDeriv2]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine triple_form_valuation_reduction.val_div_le_of_le_mul w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (hUnitBound4 _ _ (w.map_add_le hwa hwb) hwc)) hSmall9
      rw [Valuation.map_neg]; exact hUnitBound4 _ _ hwa hwb
    rw [k1_2, map_mul]
    calc w (u 3 * logDeriv2 D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * logDeriv2 D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * logDeriv2 D c) := mul_one _
  ·
    have hBlockDiv : logDeriv2 D (a / b) = D a / a - D b / b := by
      simp only [logDeriv2]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have coordinate_eq_one_of_equiv : (u 3 * b) ^ 2 * quadraticSymbol D δ q (-b) (-c) + (u 3 * a) ^ 2 * quadraticSymbol D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * logDeriv2 D c * (logDeriv2 D (a / b) + logDeriv2 D c) =
        u 3 ^ 2 * ((-a) ^ 2 * triple_form_valuation_reduction.expandedTripleForm δ q D (-a) (-c) +
          (-b) ^ 2 * triple_form_valuation_reduction.expandedTripleForm δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [triple_form_valuation_reduction.tripleForm_eq_expanded, triple_form_valuation_reduction.tripleForm_eq_expanded,
          hBlockDiv]; simp only [logDeriv2, hSumBound7, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have hZero : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [coordinate_eq_one_of_equiv, triple_form_valuation_reduction.tripleForm_expansion_identity δ q D (-a)
        (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [hSumBound7, hSumBound7, hSumBound7, hDSum]; ring) hUpperBound2 (by rw [hZero, hqPos2])
      (by rw [hZero, hDeltaNonneg])]
    have hωc : D (-c) / -c = D c / c := by rw [hSumBound7, neg_div_neg_eq]
    refine triple_form_valuation_reduction.tripleForm_expansion_valuation_le w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact hRInvariant) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [triple_form_valuation_reduction.conv δ D (u 3) a c h2 ha hc (hSumBound7 a) (hSumBound7 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hBallMem (triple_form_valuation_reduction.valuation_mul_le_of_le_one2 w
          (hMuUpper a hwa) hRInvariant))
        (triple_form_valuation_reduction.valuation_mul_le_of_le_one2 w (hSpan5 c hc) hTermBound7)
    · rw [triple_form_valuation_reduction.conv δ D (u 3) b c h2 hb hc (hSumBound7 b) (hSumBound7 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (triple_form_valuation_reduction.valuation_mul_le_of_le_one2 w (hMuUpper b hwb) hRInvariant))
        (triple_form_valuation_reduction.valuation_mul_le_of_le_one2 w (hSpan5 c hc) hSwapDiff02Bound)
    · rw [triple_form_valuation_reduction.half_symbol_neg_one_neg δ D (u 3) c h2 hc hUpperBound2 (hSumBound7 c)]
      exact triple_form_valuation_reduction.valuation_mul_le_of_le_one2 w
          (triple_form_valuation_reduction.val_div_le_of_le_mul w h2 (by rw [mul_one]; exact hSmall9)) hRInvariant
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [hSumBound7]; field_simp
      rw [e, Valuation.map_neg]; exact hTermBound7
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [hSumBound7]; field_simp
      rw [e, Valuation.map_neg]; exact hSwapDiff02Bound
    · exact triple_form_valuation_reduction.val_div_le_of_le_mul w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end ArithmeticCore.DiophantineExamples
