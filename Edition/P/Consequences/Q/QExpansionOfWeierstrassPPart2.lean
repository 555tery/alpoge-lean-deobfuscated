/- Reading edition
Derives the q-expansion of ℘ for the lattice ℤ+ℤτ by summing rows through the series for
Σ1/(w+m)². The result is −4π²(1/12 + u/(1−u)² + a double series in u and q).
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold


private lemma norm_qParam_lt_one2 (w : ℂ) (hw : 0 < w.im) : ‖cexp (2 * π * Complex.I * w)‖ < 1 :=
  norm_exp_two_pi_I_lt_one ⟨w, hw⟩

private lemma exp_nat_mul_eq_pow (N : ℕ) (x : ℂ) :
    cexp (2 * π * Complex.I * (N * x)) = cexp (2 * π * Complex.I * x) ^ N := by
  rw [← Complex.exp_nat_mul]
  ring_nf

private lemma hasSum_inv_sq_add_int (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m : ℤ => 1 / (w + m) ^ 2)
      (-(4 * (π : ℂ) ^ 2) * ∑' k : ℕ, (k : ℂ) * cexp (2 * π * Complex.I * w) ^ k) := by
  have hs : Summable (fun m : ℤ => 1 / (w + m) ^ 2) := by
    have := EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl
    simpa [one_div] using this
  refine hs.hasSum_iff.mpr ?_
  have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
  simp only [pow_one] at h
  rw [h]
  congr 1
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, div_one]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasSum_inv_sq_sub_int (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m : ℤ => 1 / (w - m) ^ 2)
      (-(4 * (π : ℂ) ^ 2) * ∑' k : ℕ, (k : ℂ) * cexp (2 * π * Complex.I * w) ^ k) := by
  have h := ((Equiv.neg ℤ).hasSum_iff (f := fun m : ℤ => 1 / (w + m) ^ 2)).mpr
    (hasSum_inv_sq_add_int w hw)
  convert h using 1
  funext m
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, sub_eq_add_neg]

private lemma hasSum_inv_int_sq :
    HasSum (fun m : ℤ => 1 / (m : ℂ) ^ 2) ((π : ℂ) ^ 2 / 3) := by
  have h6 : HasSum (fun n : ℕ => 1 / ((n : ℤ) : ℂ) ^ 2) ((π : ℂ) ^ 2 / 6) := by
    have := Complex.hasSum_ofReal.mpr hasSum_zeta_two
    push_cast at this
    simpa only [Int.cast_natCast] using this
  have hProduct2 : HasSum (fun n : ℕ => 1 / ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2) ((π : ℂ) ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr h6
    have e : ∀ n : ℕ, 1 / ((-((n : ℤ) + 1) : ℤ) : ℂ) ^ 2 = 1 / (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 := by
      intro n
      push_cast
      ring
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    simpa only [e] using h
  have h := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => 1 / (m : ℂ) ^ 2) h6 hProduct2
  convert h using 1
  ring

private lemma norm_pow_succ_le {y : ℂ} {a b : ℝ} (n k : ℕ) (ha0 : 0 ≤ a) (hA7 : a ≤ 1)
    (hb : 0 ≤ b) (hy : ‖y‖ ≤ b * a ^ n) : ‖y ^ (k + 1)‖ ≤ b ^ (k + 1) * a ^ n := by
  rw [norm_pow]
  calc ‖y‖ ^ (k + 1) ≤ (b * a ^ n) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hy _
    _ = b ^ (k + 1) * (a ^ n) ^ (k + 1) := mul_pow _ _ _
    _ ≤ b ^ (k + 1) * a ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (pow_nonneg ha0 _) (pow_le_one₀ ha0 hA7)
        (Nat.succ_ne_zero k)) (pow_nonneg hb _)

private lemma summable_double_q_series {u q : ℂ} (hu : ‖u‖ < 1) (hb : ‖u⁻¹ * q‖ < 1)
    (hu0 : u ≠ 0) :
    Summable (fun hExistsDirection : ℕ × ℕ => ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
      (u ^ (hExistsDirection.2 + 1) + u⁻¹ ^ (hExistsDirection.2 + 1) - 2) * q ^ ((hExistsDirection.1 + 1) *
          (hExistsDirection.2 + 1))) := by
  have ha0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hNonneg6 : 0 ≤ ‖u⁻¹ * q‖ := norm_nonneg _
  have hab : ‖q‖ ≤ ‖u⁻¹ * q‖ := by
    have e : ‖q‖ = ‖u‖ * ‖u⁻¹ * q‖ := by
      rw [← norm_mul, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    rw [e]
    exact mul_le_of_le_one_left hNonneg6 hu.le
  have hA7 : ‖q‖ < 1 := hab.trans_lt hb
  have hS : Summable (fun hExistsDirection : ℕ × ℕ =>
      ‖q‖ ^ hExistsDirection.1 * (4 * ((hExistsDirection.2 + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (hExistsDirection.2 + 1))) := by
    refine Summable.mul_of_nonneg (f := fun n => ‖q‖ ^ n)
      (g := fun k => 4 * ((k + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (k + 1)) ?_ ?_ ?_ ?_
    · exact summable_geometric_of_lt_one ha0 hA7
    · have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 1
        (r := ‖u⁻¹ * q‖) (by rw [Real.norm_eq_abs, abs_of_nonneg hNonneg6]; exact hb))
      convert h.mul_left 4 using 1
      funext k
      simp only [pow_one]
      ring
    · exact fun n => pow_nonneg ha0 n
    · exact fun k => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hNonneg6 _)
  refine Summable.of_norm_bounded hS ?_
  rintro ⟨n, k⟩
  dsimp only
  have e : ((k + 1 : ℕ) : ℂ) * (u ^ (k + 1) + u⁻¹ ^ (k + 1) - 2) * q ^ ((n + 1) * (k + 1)) =
      ((k + 1 : ℕ) : ℂ) * ((u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
        2 * (q ^ (n + 1)) ^ (k + 1)) := by
    rw [pow_mul, mul_pow, mul_pow]
    ring
  have h2 : ‖u * q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [norm_mul, norm_pow, pow_succ]
    calc ‖u‖ * (‖q‖ ^ n * ‖q‖) ≤ 1 * (‖q‖ ^ n * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu.le (by positivity)
      _ = ‖q‖ * ‖q‖ ^ n := by ring
      _ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := mul_le_mul_of_nonneg_right hab (by positivity)
  have h1 : ‖u⁻¹ * q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [show u⁻¹ * q ^ (n + 1) = (u⁻¹ * q) * q ^ n by ring, norm_mul, norm_pow]
  have h0 : ‖q ^ (n + 1)‖ ≤ ‖u⁻¹ * q‖ * ‖q‖ ^ n := by
    rw [norm_pow, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  have t2 := norm_pow_succ_le n k ha0 hA7.le hNonneg6 h2
  have t1 := norm_pow_succ_le n k ha0 hA7.le hNonneg6 h1
  have t0 := norm_pow_succ_le n k ha0 hA7.le hNonneg6 h0
  rw [e, norm_mul, Complex.norm_natCast]
  have tt : ‖(u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
      2 * (q ^ (n + 1)) ^ (k + 1)‖ ≤ 4 * (‖u⁻¹ * q‖ ^ (k + 1) * ‖q‖ ^ n) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := norm_add_le ((u * q ^ (n + 1)) ^ (k + 1)) ((u⁻¹ * q ^ (n + 1)) ^ (k + 1))
    linarith
  calc (((k + 1 : ℕ) : ℝ)) * ‖(u * q ^ (n + 1)) ^ (k + 1) + (u⁻¹ * q ^ (n + 1)) ^ (k + 1) -
      2 * (q ^ (n + 1)) ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * (4 * (‖u⁻¹ * q‖ ^ (k + 1) * ‖q‖ ^ n)) :=
        mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg _)
    _ = ‖q‖ ^ n * (4 * ((k + 1 : ℕ) : ℝ) * ‖u⁻¹ * q‖ ^ (k + 1)) := by ring

private lemma hasSum_row_q_series {u q : ℂ} (n : ℕ) (h2 : ‖u * q ^ (n + 1)‖ < 1)
    (h1 : ‖u⁻¹ * q ^ (n + 1)‖ < 1) (h0 : ‖q ^ (n + 1)‖ < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * (u ^ (k + 1) + u⁻¹ ^ (k + 1) - 2) *
        q ^ ((n + 1) * (k + 1)))
      ((∑' k : ℕ, (k : ℂ) * (u * q ^ (n + 1)) ^ k) + (∑' k : ℕ, (k : ℂ) * (u⁻¹ * q ^ (n + 1)) ^ k) -
        2 * ∑' k : ℕ, (k : ℂ) * (q ^ (n + 1)) ^ k) := by
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 h2).hasSum
  have s1 := (summable_pow_mul_geometric_of_norm_lt_one 1 h1).hasSum
  have s0 := (summable_pow_mul_geometric_of_norm_lt_one 1 h0).hasSum
  simp only [pow_one] at s2 s1 s0
  have G := (hasSum_nat_add_iff' 1).mpr ((s2.add s1).sub (s0.mul_left 2))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, mul_zero,
    sub_zero] at G
  convert G using 1
  funext k
  rw [pow_mul, mul_pow, mul_pow]
  ring

private noncomputable def weierstrassTerm (τ : ℍ) (z : ℂ) (x : ℤ × ℤ) : ℂ :=
  1 / (z - ((x.1 : ℂ) + (x.2 : ℂ) * τ)) ^ 2 - 1 / ((x.1 : ℂ) + (x.2 : ℂ) * τ) ^ 2

private lemma hasSum_row_zero (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) :
    HasSum (fun m : ℤ => weierstrassTerm τ z (m, 0)) (-(4 * (π : ℂ) ^ 2) *
      (1 / 12 + cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2)) := by
  have hA := hasSum_inv_sq_sub_int z h0
  rw [(hasSum_coe_mul_geometric_of_norm_lt_one (norm_qParam_lt_one2 z h0)).tsum_eq] at hA
  convert hA.sub hasSum_inv_int_sq using 1
  · funext m
    simp [weierstrassTerm]
  · ring

private lemma hasSum_row_pos (τ : ℍ) (z : ℂ) (h1 : z.im < τ.im) (n : ℕ) :
    HasSum (fun m : ℤ => weierstrassTerm τ z (m, ((n + 1 : ℕ) : ℤ))) (-(4 * (π : ℂ) ^ 2) *
      ((∑' k : ℕ, (k : ℂ) * ((cexp (2 * π * Complex.I * z))⁻¹ *
          cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k) -
        ∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k)) := by
  have hτ := τ.im_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hTauSize2 : 0 < (((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hImPosSub : 0 < (((n + 1 : ℕ) : ℂ) * τ - z).im := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
    push_cast
    nlinarith
  have hA := hasSum_inv_sq_add_int _ hImPosSub
  have hB := hasSum_inv_sq_add_int _ hTauSize2
  rw [mul_sub, Complex.exp_sub, exp_nat_mul_eq_pow, div_eq_inv_mul] at hA
  rw [exp_nat_mul_eq_pow] at hB
  convert hA.sub hB using 1
  · funext m
    simp only [weierstrassTerm]
    push_cast
    ring
  · ring

private lemma hasSum_row_neg (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) (n : ℕ) :
    HasSum (fun m : ℤ => weierstrassTerm τ z (m, -((n + 1 : ℕ) : ℤ))) (-(4 * (π : ℂ) ^ 2) *
      ((∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * z) *
          cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k) -
        ∑' k : ℕ, (k : ℂ) * (cexp (2 * π * Complex.I * τ) ^ (n + 1)) ^ k)) := by
  have hτ := τ.im_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hTauSize2 : 0 < (((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hImPosAdd : 0 < (z + ((n + 1 : ℕ) : ℂ) * τ).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
    push_cast
    positivity
  have hA := hasSum_inv_sq_sub_int _ hImPosAdd
  have hB := hasSum_inv_sq_sub_int _ hTauSize2
  rw [mul_add, Complex.exp_add, exp_nat_mul_eq_pow] at hA
  rw [exp_nat_mul_eq_pow] at hB
  convert hA.sub hB using 1
  · funext m
    simp only [weierstrassTerm]
    push_cast
    ring
  · ring

theorem weierstrassP_q_expansion (τ : ℍ) (z : ℂ) (h0 : 0 < z.im) (h1 : z.im < τ.im) :
    Summable (fun hExistsDirection : ℕ × ℕ => ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (hExistsDirection.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (hExistsDirection.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((hExistsDirection.1 + 1) * (hExistsDirection.2 + 1))) ∧
    (periodPairOf τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' hExistsDirection : ℕ × ℕ, ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (hExistsDirection.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (hExistsDirection.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((hExistsDirection.1 + 1) * (hExistsDirection.2 + 1))) := by
  have hu := norm_qParam_lt_one2 z h0
  have hu0 : cexp (2 * π * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hQLower2 : (cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) =
      cexp (2 * π * Complex.I * ((τ : ℂ) - z)) := by
    rw [mul_sub, Complex.exp_sub, div_eq_inv_mul]
  have hImTauSub : 0 < ((τ : ℂ) - z).im := by
    simp only [Complex.sub_im, UpperHalfPlane.coe_im]
    linarith
  have hb : ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ < 1 := by
    rw [hQLower2]
    exact norm_qParam_lt_one2 _ hImTauSub
  have hF := summable_double_q_series hu hb hu0
  refine ⟨hF, ?_⟩
  have hP := (periodPairOf τ).hasSum_weierstrassP z
  have hf : HasSum (weierstrassTerm τ z) ((periodPairOf τ).weierstrassP z) := by
    have h := ((periodPairOf τ).latticeEquivProd.symm.toEquiv.hasSum_iff
      (f := fun l : (periodPairOf τ).lattice => 1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)).mpr hP
    convert h using 1
    funext x
    have e1 : (periodPairOf τ).ω₁ = 1 := rfl
    have e2 : (periodPairOf τ).ω₂ = τ := rfl
    simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
      e1, e2, mul_one, weierstrassTerm]
  have hg := ((Equiv.prodComm ℤ ℤ).hasSum_iff (f := weierstrassTerm τ z)).mpr hf
  have hR : HasSum (fun n : ℤ => ∑' m : ℤ, weierstrassTerm τ z (m, n)) ((periodPairOf τ).weierstrassP z) :=
    hg.prod_fiberwise fun n => (hg.summable.prod_factor n).hasSum
  have h3 := (hasSum_nat_add_iff' 1).mpr hR.nat_add_neg
  have hRBound := (hasSum_row_zero τ z h0).tsum_eq
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, hRBound] at h3
  have hTsumSplit : ∀ n : ℕ, ∑' m : ℤ, weierstrassTerm τ z (m, ((n + 1 : ℕ) : ℤ)) +
      ∑' m : ℤ, weierstrassTerm τ z (m, -((n + 1 : ℕ) : ℤ)) = -(4 * (π : ℂ) ^ 2) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (cexp (2 * π * Complex.I * z) ^ (k + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (k + 1) - 2) *
          cexp (2 * π * Complex.I * τ) ^ ((n + 1) * (k + 1)) := by
    intro n
    have hqLower : ‖cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (norm_qParam_lt_one2 _ τ.im_pos) (Nat.succ_ne_zero n)
    have hTwoLe7 : ‖cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [norm_mul]
      calc ‖cexp (2 * π * Complex.I * z)‖ * ‖cexp (2 * π * Complex.I * τ) ^ (n + 1)‖
          ≤ ‖cexp (2 * π * Complex.I * z)‖ * 1 := mul_le_mul_of_nonneg_left hqLower.le (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hu
    have hq3 : ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) ^ (n + 1)‖ < 1 := by
      rw [show (cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ) ^ (n + 1) =
          ((cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)) *
            cexp (2 * π * Complex.I * τ) ^ n by ring, norm_mul, norm_pow]
      calc ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ *
            ‖cexp (2 * π * Complex.I * τ)‖ ^ n
          ≤ ‖(cexp (2 * π * Complex.I * z))⁻¹ * cexp (2 * π * Complex.I * τ)‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg _) (norm_qParam_lt_one2 _ τ.im_pos).le) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hb
    rw [(hasSum_row_pos τ z h1 n).tsum_eq, (hasSum_row_neg τ z h0 n).tsum_eq,
      (hasSum_row_q_series n hTwoLe7 hq3 hqLower).tsum_eq]
    ring
  simp only [hTsumSplit] at h3
  have h4 := h3.tsum_eq
  rw [tsum_mul_left] at h4
  rw [hF.tsum_prod' fun n => hF.prod_factor n]
  linear_combination -h4

end ArithmeticResults
