/- Reading edition
Applies a radical bound to the product of five consecutive linear factors to bound and
prove finiteness of primitive arithmetic progressions of five nonzero powerful integers.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial StatementData

def PowerfulProgressionBound (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPowerful (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def powerfulProgressionConst (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma powerful_mul {x y : ℤ} (hx : IsPowerful x) (hy : IsPowerful y) : IsPowerful (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma one_le_naturalRadical (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma naturalRadical_le_self {m : ℕ} (hm : m ≠ 0) : abcRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma natural_radical_mul_le4 (m n : ℕ) : abcRadical (m * n) ≤ abcRadical m * abcRadical n := by
  have hm1 := one_le_naturalRadical m
  have hn1 := one_le_naturalRadical n
  have h0 : abcRadical 0 = 1 := by simp [abcRadical]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold abcRadical
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma radical_sq_le_natAbs_of_powerful {x : ℤ} (hx0 : x ≠ 0) (hx : IsPowerful x) : abcRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold abcRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma homogenized_cast_eq_eval_div (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (homogenizedEval2 f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, homogenizedEval2]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def fiveTermPoly : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma fiveTermPoly_natDegree : fiveTermPoly.natDegree = 5 := by
  rw [fiveTermPoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma fiveTermPoly_map_separable : (fiveTermPoly.map (Int.castRingHom ℚ)).Separable := by
  have h : fiveTermPoly.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [fiveTermPoly, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma fiveTermPoly_map_eval (x : ℚ) :
    (fiveTermPoly.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [fiveTermPoly, Finset.prod_range_succ]

private lemma fiveTermPoly_homogenized (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    homogenizedEval2 fiveTermPoly a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := homogenized_cast_eq_eval_div fiveTermPoly a hr
  rw [fiveTermPoly_natDegree, fiveTermPoly_map_eval] at h
  have h' : (homogenizedEval2 fiveTermPoly a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma fiveTermPoly_expansion : fiveTermPoly =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [fiveTermPoly, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma fiveTermPoly_coeff_abs_le (i : ℕ) : |fiveTermPoly.coeff i| ≤ (50 : ℕ) := by
  rw [fiveTermPoly_expansion]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma powerful_progression_max_le {K : ℝ}
    (hCastEq : ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 fiveTermPoly a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((fiveTermPoly.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (abcRadical (b * homogenizedEval2 fiveTermPoly a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (hSelection : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ IsPowerful (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ IsPowerful a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ IsPowerful (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ IsPowerful (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, hStep16⟩ : a + 3 * r ≠ 0 ∧ IsPowerful (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, hSucc⟩ : a + 4 * r ≠ 0 ∧ IsPowerful (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have hMBound : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : IsPowerful M :=
    powerful_mul (powerful_mul (powerful_mul (powerful_mul p0 p1) p2) hStep16) hSucc
  have hNonzero : r * homogenizedEval2 fiveTermPoly a r ≠ 0 := by
    rw [fiveTermPoly_homogenized a hr]
    exact mul_ne_zero hr hMBound
  have hLow4 := hCastEq a r hSelection hNonzero
  rw [fiveTermPoly_homogenized a hr, fiveTermPoly_natDegree] at hLow4
  have hRadicalMulLe : abcRadical (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc abcRadical (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * abcRadical M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((natural_radical_mul_le4 _ _).trans
            (Nat.mul_le_mul_right _ (naturalRadical_le_self (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * abcRadical M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (radical_sq_le_natAbs_of_powerful hMBound hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (abcRadical (r * M).natAbs : ℝ) with hRDef
  have hRadAux : |(r : ℝ)| ≤ H := le_max_right _ _
  have hHomogeneous3 : |(a : ℝ)| ≤ H := le_max_left _ _
  have hOneLeH : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have hHNonneg : 0 < H := by linarith
  have hPointwise : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k hkReal hPowSplit
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg hkReal]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have hMBound8 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact hPointwise _ (by norm_num) (by norm_num)
  have hSqBound : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [hRDef]; exact_mod_cast hRadicalMulLe
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have hExp : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [hExp] at hLow4
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hHNonneg.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add hHNonneg]
    norm_num
  have hRBound : 0 ≤ R := Nat.cast_nonneg _
  have hPowerBound5 : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE hLow4 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left hSqBound (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left hPowerBound5 (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt hHNonneg.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem powerful_progression_bound_of_radical {K : ℕ → ℕ → ℕ → ℕ} (h : HomogeneousRadicalWithDenominator K) :
    PowerfulProgressionBound (powerfulProgressionConst K) := by
  intro a r hr hSelection hk
  have hB := powerful_progression_max_le (K := (K fiveTermPoly.natDegree 50 3 : ℝ))
    (fun a b hab hNonzero => h fiveTermPoly fiveTermPoly_map_separable 50 3 fiveTermPoly_coeff_abs_le a b hab hNonzero)
    hr hSelection hk
  rw [fiveTermPoly_natDegree] at hB
  have hC : ((powerfulProgressionConst K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [powerfulProgressionConst]
    norm_num
  have ha : (|a| : ℝ) ≤ ((powerfulProgressionConst K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((powerfulProgressionConst K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem finite_powerful_progressions_of_bound {B : ℕ} (h : PowerfulProgressionBound B) : PowerfulFiveTermProgressionsFinite := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, hSelection, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr hSelection hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end ArithmeticResults
