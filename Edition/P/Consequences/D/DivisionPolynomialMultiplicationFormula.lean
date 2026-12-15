/- Reading edition
Uses normalized elliptic divisibility sequence recurrences to characterize vanishing at
integer multiples and compute their x-coordinates, treating the two-torsion case
separately.
-/

module
public import P.Consequences.D.DivisionPolynomialStatements
public import P.Consequences.N.NormalizedEllipticSequenceAddition

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate
open scoped Classical

section Sequence

variable {K : Type} [Field K]

private def multipleCoordinateFormula {W : WeierstrassCurve K} (w : ℤ → K) (x : K) (P : W.toAffine.Point)
    (n : ℤ) : Prop :=
  (n • P = 0 ↔ w n = 0) ∧ (w n ≠ 0 → (n • P).xRep 0 = x - w (n + 1) * w (n - 1) / w n ^ 2)

private lemma x_add_plus_x_sub {W : WeierstrassCurve K} {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0 +
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xRep 0 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆) /
        (x₁ - x₂) ^ 2 := by
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx, Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [Affine.equation_iff] at e₁ e₂
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [← add_div, div_left_inj' hd]
  simp only [b₂, b₄, b₆]
  linear_combination 2 * e₁ + 2 * e₂

private lemma x_rep_some {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Nonsingular x y) :
    (Affine.Point.some x y h).xRep 0 = x := by
  simp

private lemma multiple_formula_succ {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (hβ : β ≠ 0) (hBetaSq2 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (hWidthBound : w 1 = 1) (two_mul_dist_le_of_geodesics : w 2 = β) (hMul7 : w 3 = γ)
    (hUniversalSpec : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) (hn : 2 ≤ n)
    (ih : ∀ j : ℤ, 0 ≤ j → j ≤ n → multipleCoordinateFormula w x (Affine.Point.some x y h) j) :
    multipleCoordinateFormula w x (Affine.Point.some x y h) (n + 1) := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := x_rep_some h
  have hsucc : ∀ m : ℤ, (m + 1) • P = m • P + P := fun m => by rw [add_zsmul, one_zsmul]
  have hpred : ∀ m : ℤ, (m - 1) • P = m • P - P := fun m => by
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
  have hFixTwoP : (2 : ℤ) • P = P + P := two_zsmul P
  have c2 := ih 2 (by norm_num) hn
  have hP4 : P + P ≠ 0 := by
    rw [← hFixTwoP]
    exact fun h0 => hβ (by rw [← two_mul_dist_le_of_geodesics]; exact c2.1.mp h0)
  have cn := ih n (by omega) le_rfl
  have counting_bound_on_lift_image := ih (n - 1) (by omega) (by omega)
  by_cases hA : (n - 1) • P = 0
  ·
    have hLogBound : n • P = P := by
      rw [show n = n - 1 + 1 by ring, hsucc, hA, zero_add]
    have hwPredNe : w (n - 1) = 0 := counting_bound_on_lift_image.1.mp hA
    have hn2 : n ≠ 2 := by
      rintro rfl
      have h1 : ((2 : ℤ) - 1) • P = P := by norm_num
      exact hP0 (h1 ▸ hA)
    have hn3 : n ≠ 3 := by
      rintro rfl
      norm_num at hA
      exact hP4 (by rw [← hFixTwoP]; exact hA)
    have hDeltaPow := ih (n - 2) (by omega) (by omega)
    have hPowerMap := ih (n - 3) (by omega) (by omega)
    have hP2 : (n - 2) • P = -P := by
      rw [show n - 2 = n - 1 - 1 by ring, hpred, hA, zero_sub]
    have hPowLe3 : (n - 3) • P = -(P + P) := by
      rw [show n - 3 = n - 1 - 2 by ring, sub_zsmul, hA, hFixTwoP, zero_add]
    have hWeightAux4 : w (n - 2) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP2 ▸ hDeltaPow.1.mpr h0)
    have hPowBound : w (n - 3) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP4) (hPowLe3 ▸ hPowerMap.1.mpr h0)
    have hwn : w n ≠ 0 := fun h0 => hP0 (hLogBound ▸ cn.1.mpr h0)
    have s1 := hUniversalSpec (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 2 = n - 3 by ring,
      show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring, hwPredNe] at s1
    have s2 := hUniversalSpec n
    rw [hwPredNe] at s2
    have k1_2 := cons (n - 2)
    rw [show n - 2 + 2 = n by ring, show n - 2 - 1 = n - 3 by ring,
      show n - 2 - 2 = n - 4 by ring, show n - 2 + 1 = n - 1 by ring, hwPredNe] at k1_2
    have hYw : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at s1
      have : β ^ 2 * w n * w (n - 2) = 0 := by linear_combination -s1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hwn) hWeightAux4 this
    have hPAux9 : (n + 1) • P = P + P := by rw [hsucc, hLogBound]
    refine ⟨⟨fun h0 => absurd (hPAux9 ▸ h0) hP4, fun h0 => absurd h0 hYw⟩, fun _ => ?_⟩
    rw [hPAux9, ← hFixTwoP, c2.2 (by rw [two_mul_dist_le_of_geodesics]; exact hβ), show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, show n + 1 + 1 = n + 2 by ring,
      show n + 1 - 1 = n by ring, hWidthBound, two_mul_dist_le_of_geodesics, hMul7]
    have e2 : w (n + 2) = -γ * w n ^ 2 / w (n - 2) := by
      field_simp
      linear_combination s2
    have e1 : w (n + 1) = β ^ 2 * w n * w (n - 2) / w (n - 3) := by
      field_simp
      linear_combination s1
    have e0 : w n = -β ^ 2 * w (n - 2) ^ 3 / w (n - 3) ^ 2 := by
      field_simp
      linear_combination k1_2
    rw [e2, e1, e0]
    field_simp
  by_cases hB : n • P = 0
  ·
    have hwn : w n = 0 := cn.1.mp hB
    have hP1 : (n - 1) • P = -P := by rw [hpred, hB, zero_sub]
    have hwPredNe : w (n - 1) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP1 ▸ counting_bound_on_lift_image.1.mpr h0)
    have k := cons (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 1 = n - 2 by ring,
      show n - 1 - 2 = n - 3 by ring, show n - 1 + 1 = n by ring, hwn] at k
    have hYw : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0] at k
      have : β ^ 2 * w (n - 1) ^ 3 = 0 := by linear_combination k
      exact mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 3 hwPredNe) this
    have hPAux9 : (n + 1) • P = P := by rw [hsucc, hB, zero_add]
    refine ⟨⟨fun h0 => absurd (hPAux9 ▸ h0) hP0, fun h0 => absurd h0 hYw⟩, fun _ => ?_⟩
    rw [hPAux9, hxP, show n + 1 - 1 = n by ring, hwn]
    simp
  ·
    have hwn : w n ≠ 0 := fun h0 => hB (cn.1.mpr h0)
    have hwPredNe : w (n - 1) ≠ 0 := fun h0 => hA (counting_bound_on_lift_image.1.mpr h0)
    have xn1 := counting_bound_on_lift_image.2 hwPredNe
    rw [show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring] at xn1
    by_cases hC : (n + 1) • P = 0
    · have hLogBound : n • P = -P := by
        rw [hsucc] at hC
        exact eq_neg_of_add_eq_zero_left hC
      have isFormula_exists_le := cn.2 hwn
      rw [hLogBound, Affine.Point.xRep_neg, hxP] at isFormula_exists_le
      have hYw : w (n + 1) = 0 := by
        have h0 : w (n + 1) * w (n - 1) / w n ^ 2 = 0 := by linear_combination isFormula_exists_le
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_right hwPredNe
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hwn
      exact ⟨⟨fun _ => hYw, fun _ => hC⟩, fun h0 => absurd hYw h0⟩
    · rcases hQ : n • P with _ | ⟨isFormula_exists_le, sub_mem_comm, hn'⟩
      · exact absurd (by rw [hQ]; rfl) hB
      have hXRep3 := cn.2 hwn
      rw [hQ, x_rep_some] at hXRep3
      have hNonzero5 : isFormula_exists_le ≠ x := by
        intro hx
        rcases (Affine.Point.X_eq_iff (h₁ := hn') (h₂ := h)).mp hx with h0 | h0
        · apply hA
          rw [hpred, hQ, h0, sub_self]
        · apply hC
          rw [hsucc, hQ, h0, neg_add_cancel]
      have hYw : w (n + 1) ≠ 0 := by
        intro h0
        apply hNonzero5
        rw [hXRep3, h0]
        simp
      refine ⟨⟨fun h0 => absurd h0 hC, fun h0 => absurd h0 hYw⟩, fun _ => ?_⟩
      have hsum := x_add_plus_x_sub hn' h hNonzero5
      rw [← hQ, ← hsucc, ← hpred, xn1] at hsum
      have hCubicLower := cons n
      have e : w (n - 2) = ((6 * x ^ 2 + W.b₂ * x + W.b₄) * w (n + 1) * w n * w (n - 1) -
          (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * w n ^ 3 -
            w (n + 2) * w (n - 1) ^ 2) / w (n + 1) ^ 2 := by
        rw [← hBetaSq2]
        field_simp
        linear_combination hCubicLower
      have hd : isFormula_exists_le - x = -(w (n + 1) * w (n - 1)) / w n ^ 2 := by rw [hXRep3]; ring
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring]
      rw [hd, hXRep3, e] at hsum
      rw [eq_sub_of_add_eq hsum]
      field_simp
      ring


private lemma multiple_formula_of_beta_ne_zero {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (hBetaDef : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β ≠ 0)
    (hBetaSq2 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (hγ : γ = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈)
    (w0 : w 0 = 0) (hWidthBound : w 1 = 1) (two_mul_dist_le_of_geodesics : w 2 = β) (hMul7 : w 3 = γ) (hPointEDSNeg : ∀ m, w (-m) = -w m)
    (hUniversalSpec : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) : multipleCoordinateFormula w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := x_rep_some h
  have hy : y ≠ W.toAffine.negY x y := by
    intro e
    apply hβ
    rw [hBetaDef]
    simp only [Affine.negY] at e
    linear_combination e
  have fourthPowerBaseSet : multipleCoordinateFormula w x P 2 := by
    have hq : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := hBetaSq2 ▸ pow_ne_zero 2 hβ
    have hP4 : (2 : ℤ) • P ≠ 0 := by
      rw [two_zsmul, Affine.Point.add_self_of_Y_ne hy]
      exact Affine.Point.some_ne_zero _
    refine ⟨⟨fun h0 => absurd h0 hP4,
      fun h0 => absurd (two_mul_dist_le_of_geodesics ▸ h0) hβ⟩, fun _ => ?_⟩
    rw [two_zsmul, Affine.Point.xRep_add_self_of_Y_ne h hy, show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, hWidthBound, two_mul_dist_le_of_geodesics, hMul7, hBetaSq2, hγ]
    simp only [Matrix.cons_val_zero]
    rw [show 4 * x ^ 3 + W.toAffine.b₂ * x ^ 2 + 2 * W.toAffine.b₄ * x + W.toAffine.b₆ =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ from rfl, mul_one, eq_sub_iff_add_eq,
      ← add_div, div_eq_iff hq]
    ring
  have nat : ∀ k : ℕ, multipleCoordinateFormula w x P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact ⟨by simp [w0], fun h0 => absurd w0 h0⟩
      | 1, _ =>
        refine ⟨by simp [hWidthBound, hP0], fun _ => ?_⟩
        simp [hxP, w0]
      | 2, _ => exact fourthPowerBaseSet
      | k + 3, ih =>
        have := multiple_formula_succ h w β γ hβ hBetaSq2 hWidthBound two_mul_dist_le_of_geodesics hMul7 hUniversalSpec cons ((k + 2 : ℕ) : ℤ)
          (by push_cast; omega) (fun j hj0 hjk => by
            obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
            exact ih i (by omega))
        rw [show ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
        exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have c := nat k
    refine ⟨by rw [neg_zsmul, neg_eq_zero, hPointEDSNeg, neg_eq_zero]; exact c.1, fun hw => ?_⟩
    have hwk : w k ≠ 0 := fun h0 => hw (by rw [hPointEDSNeg, h0, neg_zero])
    rw [neg_zsmul, Affine.Point.xRep_neg, c.2 hwk, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring,
      show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, hPointEDSNeg, hPointEDSNeg, hPointEDSNeg]
    ring

private lemma multiple_formula_of_beta_eq_zero {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (hBetaDef : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β = 0) (hγ : γ ≠ 0)
    (hWidthBound : w 1 = 1) (hMul7 : w 3 = γ) (hPointEDSNeg : ∀ m, w (-m) = -w m)
    (hEvenZero : ∀ m, Even m → w m = 0)
    (hUniversalSpec : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (n : ℤ) : multipleCoordinateFormula w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := x_rep_some h
  have hy : y = W.toAffine.negY x y := by
    simp only [Affine.negY]
    linear_combination hBetaDef.symm.trans hβ
  have hP4 : P + P = 0 := Affine.Point.add_self_of_Y_eq hy
  have hOddPairNe : ∀ k : ℕ, w (2 * k + 1) ≠ 0 ∧ w (2 * k + 3) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simp [hWidthBound], by simp [hMul7, hγ]⟩
    | succ k ih =>
      refine ⟨by rw [show 2 * ((k + 1 : ℕ) : ℤ) + 1 = 2 * k + 3 by push_cast; ring]; exact ih.2,
        ?_⟩
      have s := hUniversalSpec (2 * k + 3)
      rw [show (2 * k + 3 : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
        show (2 * k + 3 : ℤ) - 2 = 2 * k + 1 by ring, hβ] at s
      intro h0
      rw [h0, zero_mul] at s
      have : γ * w (2 * k + 3) ^ 2 = 0 := by linear_combination s
      exact mul_ne_zero hγ (pow_ne_zero 2 ih.2) this
  have hodd : ∀ m : ℤ, ¬ Even m → w m ≠ 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hm
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact (hOddPairNe k).1
    · rcases k with _ | k
      · simpa using (hOddPairNe 0).1
      · have e : 2 * -((k + 1 : ℕ) : ℤ) + 1 = -(2 * k + 1) := by push_cast; ring
        rw [e, hPointEDSNeg, neg_ne_zero]
        exact (hOddPairNe k).1
  have growthLabelVertex : ∀ m : ℤ, m • P = 0 ↔ Even m := by
    intro m
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · simp only [even_two_mul, iff_true]
      rw [two_mul, add_zsmul, ← zsmul_add, hP4, zsmul_zero]
    · simp only [Int.not_even_two_mul_add_one, iff_false]
      rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, hP4, zsmul_zero, zero_add, one_zsmul]
      exact hP0
  refine ⟨(growthLabelVertex n).trans ⟨hEvenZero n, fun h0 => by_contra fun hn => hodd n hn h0⟩, fun hw => ?_⟩
  have hn : ¬ Even n := fun he => hw (hEvenZero n he)
  have hLogBound : n • P = P := by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, hP4, zsmul_zero, zero_add, one_zsmul]
  have hw1 : w (n + 1) = 0 := hEvenZero _ (by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    exact ⟨j + 1, by ring⟩)
  rw [hLogBound, hxP, hw1]
  ring

end Sequence

section EllipticDivisibility

private lemma norm_eds_two_three_two (n : ℕ) : normEDS (2 : ℤ) 3 2 n = n := by
  induction n using normEDSRec with
  | zero => simp
  | one => simp
  | two => simp
  | three => simp
  | four => norm_num [normEDS_four]
  | even m h1 h2 h3 h4 h5 =>
    have e := normEDS_even (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 3)
    push_cast at h1 h2 h3 h4 h5 ⊢
    rw [show (m : ℤ) + 3 - 1 = m + 2 by ring, show (m : ℤ) + 3 + 2 = m + 5 by ring,
      show (m : ℤ) + 3 - 2 = m + 1 by ring, show (m : ℤ) + 3 + 1 = m + 4 by ring,
      h1, h2, h3, h4, h5] at e
    refine mul_right_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    rw [e]
    ring
  | odd m h1 h2 h3 h4 =>
    have e := normEDS_odd (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 2)
    push_cast at h1 h2 h3 h4 ⊢
    rw [show (m : ℤ) + 2 + 2 = m + 4 by ring, show (m : ℤ) + 2 - 1 = m + 1 by ring,
      show (m : ℤ) + 2 + 1 = m + 3 by ring, h1, h2, h3, h4] at e
    rw [e]
    ring

private noncomputable abbrev universalEDS : ℤ → MvPolynomial (Fin 3) ℤ :=
  normEDS (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)

private lemma universal_eds_ne_zero {n : ℤ} (hn : n ≠ 0) : universalEDS n ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval ![(2 : ℤ), 3, 6]) h0
  rw [map_normEDS] at h1
  norm_num at h1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [norm_eds_two_three_two] at h1
    exact hn (by exact_mod_cast h1)
  · rw [normEDS_neg, norm_eds_two_three_two, neg_eq_zero] at h1
    exact hn (by rw [neg_eq_zero]; exact_mod_cast h1)

private def edsConservationIdentity {R : Type} [CommRing R] (w : ℤ → R) (b k : R) (n : ℤ) : Prop :=
  w (n + 2) * w (n - 1) ^ 2 + w (n - 2) * w (n + 1) ^ 2 =
    k * w (n + 1) * w n * w (n - 1) - b ^ 2 * w n ^ 3

private lemma universal_eds_conservation
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    (n : ℤ) : edsConservationIdentity universalEDS (MvPolynomial.X 0) (MvPolynomial.X 2) n := by
  have hUniversalSpec := hS (MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)
  have step : ∀ N : ℤ, universalEDS (N - 1) ≠ 0 →
      edsConservationIdentity universalEDS (MvPolynomial.X 0) (MvPolynomial.X 2) N →
      edsConservationIdentity universalEDS (MvPolynomial.X 0) (MvPolynomial.X 2) (N + 1) := by
    intro N hN hs
    unfold edsConservationIdentity at hs ⊢
    apply mul_left_cancel₀ hN
    have hKPow := hUniversalSpec (N + 1)
    have hCastNonneg2 := hUniversalSpec N
    rw [show N + 1 + 2 = N + 3 by ring, show N + 1 - 2 = N - 1 by ring,
      show N + 1 + 1 = N + 2 by ring, show N + 1 - 1 = N by ring] at hKPow ⊢
    linear_combination universalEDS N ^ 2 * hKPow + universalEDS (N + 2) * hs -
      universalEDS (N + 1) ^ 2 * hCastNonneg2
  have nat : ∀ k : ℕ, edsConservationIdentity universalEDS (MvPolynomial.X 0) (MvPolynomial.X 2) k := by
    intro k
    induction k with
    | zero =>
      unfold edsConservationIdentity
      simp [normEDS_neg]
    | succ k ih =>
      rcases k with _ | k
      · unfold edsConservationIdentity
        norm_num [normEDS_neg]
      rcases k with _ | k
      · unfold edsConservationIdentity
        norm_num [normEDS_four]
        ring
      have := step ((k + 2 : ℕ) : ℤ) (universal_eds_ne_zero (by push_cast; omega)) ih
      rw [show ((k + 2 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
      exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have s := nat k
    unfold edsConservationIdentity at s ⊢
    rw [show -(k : ℤ) + 2 = -((k : ℤ) - 2) by ring, show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring,
      show -(k : ℤ) - 2 = -((k : ℤ) + 2) by ring, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring]
    simp only [normEDS_neg]
    linear_combination -s

private lemma norm_eds_conservation
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    {R : Type} [CommRing R] (b c k : R) (n : ℤ) :
    edsConservationIdentity (normEDS b c (c * k - b ^ 4)) b k n := by
  have s := congrArg (MvPolynomial.aeval (R := ℤ) ![b, c, k]) (universal_eds_conservation hS n)
  simp only [map_add, map_sub, map_mul, map_pow, map_normEDS, MvPolynomial.aeval_X] at s
  simpa [edsConservationIdentity] using s

end EllipticDivisibility


section CurveCells

variable {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K)

private noncomputable def pointEDS (n : ℤ) : K :=
  normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

private lemma eval_psi_eq_point_eds (n : ℤ) : (W.ψ n).evalEval x y = pointEDS W x y n := by
  have := map_normEDS (b := W.ψ₂) (c := C W.Ψ₃) (d := C W.preΨ₄)
    (f := (evalRingHom x).comp (evalRingHom (C y))) n
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, eval_C] at this
  rw [pointEDS, ← Affine.evalEval_polynomialY]
  exact this

private lemma eval_eq_of_coordinate_ring_eq {f g : K[X][Y]}
    (hfg : AdjoinRoot.mk W.toAffine.polynomial f = AdjoinRoot.mk W.toAffine.polynomial g)
    (he : W.toAffine.Equation x y) : f.evalEval x y = g.evalEval x y := by
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_mk.mp hfg
  have h0 : W.toAffine.polynomial.evalEval x y = 0 := he
  rw [← sub_eq_zero, ← evalEval_sub, hc, evalEval_mul, h0, zero_mul]

private lemma eval_psi_sq_eq_point_eds_sq (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = pointEDS W x y n ^ 2 := by
  have h1 := Affine.CoordinateRing.mk_Ψ_sq W n
  rw [← Affine.CoordinateRing.mk_ψ, ← map_pow] at h1
  have h2 := eval_eq_of_coordinate_ring_eq W x y h1 he
  rw [evalEval_pow, evalEval_C, eval_psi_eq_point_eds] at h2
  exact h2.symm

private lemma eval_phi_eq_point_eds_expression (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.Φ n).eval x = x * pointEDS W x y n ^ 2 -
      pointEDS W x y (n + 1) * pointEDS W x y (n - 1) := by
  have h1 := eval_eq_of_coordinate_ring_eq W x y (Affine.CoordinateRing.mk_φ W n) he
  rw [evalEval_C, WeierstrassCurve.φ, evalEval_sub, evalEval_mul, evalEval_mul, evalEval_pow,
    evalEval_C, eval_X, eval_psi_eq_point_eds, eval_psi_eq_point_eds, eval_psi_eq_point_eds] at h1
  exact h1.symm

private lemma psi_two_sq_eq_cubic (he : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [Affine.equation_iff] at he
  simp only [b₂, b₄, b₆]
  linear_combination 4 * he

private lemma eval_psi_three :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp only [Ψ₃, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat]

private lemma eval_pre_psi_four (he : W.toAffine.Equation x y) :
    W.preΨ₄.eval x = W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) -
      (2 * y + W.a₁ * x + W.a₃) ^ 4 := by
  have h4 : (2 * y + W.a₁ * x + W.a₃) ^ 4 =
      (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) ^ 2 := by
    rw [← psi_two_sq_eq_cubic W x y he]
    ring
  rw [h4, eval_psi_three]
  simp only [preΨ₄, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat, b₂, b₄, b₆,
    b₈]
  ring

private lemma psi_three_ne_zero_of_psi_two_zero (h : W.toAffine.Nonsingular x y)
    (hβ : 2 * y + W.a₁ * x + W.a₃ = 0) : W.Ψ₃.eval x ≠ 0 := by
  rw [Affine.nonsingular_iff] at h
  obtain ⟨he, hn⟩ := h
  rw [Affine.equation_iff] at he
  have hX : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rcases hn with hn | hn
    · exact hn
    · exact absurd (by linear_combination hβ) hn
  have key : W.Ψ₃.eval x = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    rw [eval_psi_three]
    simp only [b₂, b₄, b₆, b₈]
    linear_combination ((W.a₁ ^ 2 + 2 * W.a₂) * y - W.a₁ * W.a₂ * x - W.a₁ * W.a₄ +
      W.a₂ * W.a₃ + 3 * W.a₃ * x + 6 * x * y) * hβ + (-W.a₁ ^ 2 - 4 * W.a₂ - 12 * x) * he
  rw [key, neg_ne_zero]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hX)

end CurveCells

private lemma norm_eds_recurrence_of_input (hW : NormEDSIsElliptic) {R : Type} [CommRing R]
    (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := hW R b c d m 2 1
  simp only [IsEllipticNet.rel, add_zero, show (2 : ℤ) + 1 = 3 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num, normEDS_one, normEDS_two, normEDS_three] at h
  linear_combination h

public theorem multiplication_formula_of_recurrence : EllipticSequenceImpliesDivision := by
  intro hW K _ W x y h n
  have hS := fun (R : Type) [CommRing R] (b c d : R) (m : ℤ) => norm_eds_recurrence_of_input hW b c d m
  have he := h.1
  have hδ := eval_pre_psi_four W x y he
  have hPointEDS : ∀ m, pointEDS W x y m = normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x)
      (W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) - (2 * y + W.a₁ * x + W.a₃) ^ 4) m := by
    intro m
    rw [pointEDS, hδ]
  have hUniversalSpec : ∀ m, pointEDS W x y (m + 2) * pointEDS W x y (m - 2) =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 * pointEDS W x y (m + 1) * pointEDS W x y (m - 1) -
        W.Ψ₃.eval x * pointEDS W x y m ^ 2 := fun m => hS K _ _ _ m
  have cons : ∀ m, pointEDS W x y (m + 2) * pointEDS W x y (m - 1) ^ 2 +
      pointEDS W x y (m - 2) * pointEDS W x y (m + 1) ^ 2 =
        (6 * x ^ 2 + W.b₂ * x + W.b₄) * pointEDS W x y (m + 1) * pointEDS W x y m *
          pointEDS W x y (m - 1) - (2 * y + W.a₁ * x + W.a₃) ^ 2 * pointEDS W x y m ^ 3 := by
    intro m
    simp only [hPointEDS]
    exact norm_eds_conservation hS _ _ _ m
  have hPointEDSNeg : ∀ m, pointEDS W x y (-m) = -pointEDS W x y m := fun m => normEDS_neg ..
  have hWidthBound : pointEDS W x y 1 = 1 := normEDS_one ..
  have hMul7 : pointEDS W x y 3 = W.Ψ₃.eval x := normEDS_three ..
  have derivation_triangular_induction : multipleCoordinateFormula (pointEDS W x y) x (Affine.Point.some x y h) n := by
    by_cases hβ : 2 * y + W.a₁ * x + W.a₃ = 0
    · refine multiple_formula_of_beta_eq_zero h _ _ _ rfl hβ (psi_three_ne_zero_of_psi_two_zero W x y h hβ) hWidthBound hMul7 hPointEDSNeg
        (fun m hm => ?_) hUniversalSpec n
      simp [pointEDS, normEDS, hm, hβ]
    · exact multiple_formula_of_beta_ne_zero h _ _ _ rfl hβ (psi_two_sq_eq_cubic W x y he) (eval_psi_three W x)
        (normEDS_zero ..) hWidthBound (normEDS_two ..) hMul7 hPointEDSNeg hUniversalSpec cons n
  have hΨ := eval_psi_sq_eq_point_eds_sq W x y he n
  have hΦ := eval_phi_eq_point_eds_expression W x y he n
  refine ⟨by rw [hΨ, pow_eq_zero_iff two_ne_zero]; exact derivation_triangular_induction.1, fun hNonzero => ?_⟩
  have hwn : pointEDS W x y n ≠ 0 := fun h0 => hNonzero (by rw [hΨ, h0]; ring)
  rw [derivation_triangular_induction.2 hwn, hΦ, hΨ]
  field_simp

public theorem division_polynomial_mul_formula : DivisionPolynomialMultiplication :=
  multiplication_formula_of_recurrence normEDS_is_elliptic_sequence

end ArithmeticResults
