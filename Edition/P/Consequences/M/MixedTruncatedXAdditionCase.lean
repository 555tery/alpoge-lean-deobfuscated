/- Reading edition
Derives the truncated x-coordinate addition law from nonarchimedean root bounds when one
x-coordinate has absolute value at least one and the other lies below one.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_add_le (hWitness : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (hWitness x y).trans (max_le hx hy)

private lemma nonarchimedean_sub_le (hWitness : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_le hWitness hx (by rwa [v.map_neg])

private lemma abs_sub_eq_left_of_lt (hWitness : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := hWitness)

theorem mixed_addition_of_x_root_bounds : XRootBoundsImplyMixedCase := by
  classical
  intro hDegTau K _ v W hWitness ⟨hb₂, hB4, hB6_2, hbEight, hbEightNe⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with hrDef2
  have hβ : 0 < β := v.pos hbEightNe
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [hrDef2, Real.sqrt_lt' one_pos, one_pow]; exact hbEight
  have hrSq : r ^ 2 = β := Real.sq_sqrt hβ.le
  have hComparison35 : β ≤ r := by nlinarith
  have hpos : ∀ R, truncatedXSize v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have hqLower : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have hQSize3 : truncatedXSize v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : truncatedXSize v W (P + Q) = q ∧ truncatedXSize v W (P - Q) = q by
    have hPSize : truncatedXSize v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have hBetaUpper3 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [TruncatedXAdditionAt, h.1, h.2, hPSize, hQSize3, min_eq_right hqLower.le, max_eq_left hqLower.le, div_one,
      one_mul, max_eq_left hBetaUpper3]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨hQSize3, hQSize3⟩
  have hQNonneg : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := hDegTau K v W hWitness P Q hP0 hQNonneg _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have haAux6 : a ≤ a ^ 2 := by nlinarith
  have hOneLeASq : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := nonarchimedean_add_le hWitness le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [abs_sub_eq_left_of_lt hWitness hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have hDiff3 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine nonarchimedean_add_le hWitness (nonarchimedean_add_le hWitness ?_ ?_) (le_mul_of_one_le_right hβ.le hOneLeASq)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right hB4 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul hB6_2 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left haAux6 hβ.le)
  have hProdBound : xProductNumerator W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold xProductNumerator
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact nonarchimedean_add_le hWitness v.map_one.le v.map_one.le
  have ht : v (xSumNumerator W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have hbLeQ : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold xSumNumerator
    refine nonarchimedean_add_le hWitness (nonarchimedean_add_le hWitness (nonarchimedean_add_le hWitness ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right haAux6 hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul hB4 hsum (v.nonneg _) hβ.le, mul_le_mul hComparison35 haAux6 ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le hOneLeASq]
  rcases lt_or_ge r b with computable_bound_principle | hSumBound
  · have hqb : q = b := max_eq_left computable_bound_principle.le
    have hBetaBound : β < b ^ 2 := by nlinarith [mul_lt_mul'' computable_bound_principle computable_bound_principle hr.le hr.le]
    have hs : v (xProductNumerator W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [hProdBound, abs_sub_eq_left_of_lt hWitness, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left hBetaBound (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left hqLower.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right hSumBound
    have hs : v (xProductNumerator W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [hProdBound, hu, hqr, hrSq]
      refine nonarchimedean_sub_le hWitness ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul hSumBound hSumBound hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have hPLeXSq : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → truncatedXSize v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨hPLeXSq _ hA, hPLeXSq _ hB⟩

end ArithmeticResults
