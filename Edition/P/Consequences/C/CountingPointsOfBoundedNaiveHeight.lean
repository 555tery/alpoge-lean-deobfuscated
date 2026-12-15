/- Reading edition
Bounds the number of rational elliptic curve points of bounded naive height by counting
rational x-coordinates and showing each nonzero fiber contains at most two points.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

@[expose] public section

namespace ArithmeticResults

open Real WeierstrassCurve

private def boundedRationals (E : ℕ) : Finset ℚ :=
  (Finset.Icc (-(E : ℤ)) E ×ˢ Finset.Icc 1 E).image fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)

private theorem card_bounded_rationals_le (E : ℕ) : (boundedRationals E).card ≤ (2 * E + 1) * E := by
  refine Finset.card_image_le.trans ?_
  have h : ((E : ℤ) + 1 - -(E : ℤ)).toNat = 2 * E + 1 := by omega
  rw [Finset.card_product, Int.card_Icc, Nat.card_Icc, h, Nat.add_sub_cancel]

private theorem mem_bounded_rationals_of_log_le {x : ℚ} {H : ℕ}
    (hx : Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) ≤ H) :
    x ∈ boundedRationals ⌊exp (H : ℝ)⌋₊ := by
  have hpos : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le x.den_pos (le_max_right _ _)
  have hle : max x.num.natAbs x.den ≤ ⌊exp (H : ℝ)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp hpos).1 hx)
  refine Finset.mem_image.2 ⟨(x.num, x.den), ?_, ?_⟩
  · have h1 := le_trans (le_max_left _ _) hle
    have h2 := le_trans (le_max_right _ _) hle
    have h3 := x.den_pos
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · exact Rat.num_div_den x

private theorem eq_or_neg_of_x_rep_eq {A B : ℤ} {P Q : ShortCurvePoint A B} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : Q = P ∨ Q = -P := by
  refine Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ?_
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some x' y' hxy' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

private theorem x_rep_mem_of_naive_height_le {A B : ℤ} {P : ShortCurvePoint A B} {H : ℕ}
    (hP : P ≠ 0) (hH : P.naiveHeight ≤ H) : P.xRep 0 ∈ boundedRationals ⌊exp (H : ℝ)⌋₊ := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hxy =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some,
      Rat.logHeight₁_eq_log_max] at hH
    rw [Affine.Point.xRep_some]
    exact mem_bounded_rationals_of_log_le hH

private theorem floor_exp_le_three_pow (H : ℕ) : ⌊exp (H : ℝ)⌋₊ ≤ 3 ^ H := by
  have h : exp (H : ℝ) ≤ 3 ^ H := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le H
  exact_mod_cast (Nat.floor_le (Real.exp_pos _).le).trans h

theorem card_le_of_naive_height_le : BoundedHeightPointCount := by
  intro A B _ H s hs
  have hFiberSum : ∀ q ∈ (s.erase 0).image (fun P ↦ P.xRep 0),
      ((s.erase 0).filter (fun P ↦ P.xRep 0 = q)).card ≤ 2 := by
    intro q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
    refine (Finset.card_le_card fun Q hQ ↦ ?_).trans (Finset.card_le_two (a := P) (b := -P))
    rw [Finset.mem_filter] at hQ
    have hQP := eq_or_neg_of_x_rep_eq (Finset.ne_of_mem_erase hP)
      (Finset.ne_of_mem_erase hQ.1) hQ.2.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hQP
  have himage : (s.erase 0).image (fun P ↦ P.xRep 0) ⊆ boundedRationals ⌊exp (H : ℝ)⌋₊ :=
    Finset.image_subset_iff.2 fun P hP ↦ x_rep_mem_of_naive_height_le
      (Finset.ne_of_mem_erase hP) (hs P (Finset.mem_of_mem_erase hP))
  have hCardLePrime : (s.erase 0).card ≤ 2 * ((2 * ⌊exp (H : ℝ)⌋₊ + 1) * ⌊exp (H : ℝ)⌋₊) :=
    (Finset.card_le_mul_card_image _ 2 hFiberSum).trans
      (Nat.mul_le_mul_left 2 ((Finset.card_le_card himage).trans (card_bounded_rationals_le _)))
  have hpred : s.card - 1 ≤ (s.erase 0).card := Finset.pred_card_le_card_erase
  have hcard : s.card ≤ 2 * ((2 * ⌊exp (H : ℝ)⌋₊ + 1) * ⌊exp (H : ℝ)⌋₊) + 1 := by omega
  have hE := floor_exp_le_three_pow H
  have h1 : 1 ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
  have hGrowth : 9 ^ H = 3 ^ H * 3 ^ H := by rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
  have hExpMul := Nat.mul_le_mul hE hE
  have hee := Nat.le_mul_self (3 ^ H)
  unfold sevenNinePow
  rw [hGrowth]
  nlinarith

end ArithmeticResults
