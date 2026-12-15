/- Reading edition
Proves additivity of integer log height on products of powers and combines explicit
parameter estimates into a growth iterate bound and a combined height inequality.
-/

module
public import P.Arithmetic.N.NormHeightBoundAssembly
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section
noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.HeightArithmetic
open ArithmeticCore.V.Vojta

theorem integerLogHeight_nonneg (m : ℤ) : 0 ≤ integerLogHeight m :=
  Real.log_nonneg (le_max_left _ _)

theorem integer_log_height_eq_log_abs_of_ne_zero6 {m : ℤ} (hm : m ≠ 0) : integerLogHeight m = Real.log |(m : ℝ)| := by
  rw [integerLogHeight, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem logHeight_pow_mul_pow {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    integerLogHeight (m ^ a * n ^ e) = a * integerLogHeight m + e * integerLogHeight n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [integer_log_height_eq_log_abs_of_ne_zero6 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)),
      integer_log_height_eq_log_abs_of_ne_zero6 hm,
    integer_log_height_eq_log_abs_of_ne_zero6 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem integer_log_height_pow3 {m : ℤ} (hm : m ≠ 0) (n : ℕ) : integerLogHeight (m ^ n) = n * integerLogHeight m := by
  simpa using logHeight_pow_mul_pow hm one_ne_zero n 0

theorem integer_log_height_coeff_le {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) (m : σ →₀ ℕ) :
    integerLogHeight (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc integerLogHeight (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem constants_le_iterate99 {G : ℕ → ℕ} (hG : Good G) {g d t a e k equalityExponent bs B exists_parity_vector N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (heAux4 : e + k ≤ G (g + a))
    (hgs : equalityExponent = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (hInW : exists_parity_vector = G equalityExponent + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + exists_parity_vector) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, hStep17, -⟩ := growth_closure_properties_hold G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (hStep17 _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (hStep17 _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (hStep17 _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have hdNonneg : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have hgGrowth : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up hdNonneg zero_le_one) (ht.trans hgGrowth)
  have hDtgBound : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have haBound5 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) hDtgBound
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) haBound5)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans heAux4).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans heAux4).trans h7
  have hda : d + a ≤ G^[8] g := add (up hdNonneg (by norm_num)) (up haBound5 (by norm_num))
  have hDaeBound : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have hDaekBound : d + a + e + k ≤ G^[10] g := add hDaeBound (up hk (by norm_num))
  have hgs' : G equalityExponent ≤ G^[12] g := hgs ▸ app (add hDaekBound (up h0 (by norm_num)))
  have hGgaBound : G g + g + a ≤ G^[6] g :=
    add (up (add hgGrowth (up h0 (by norm_num))) (by norm_num)) (up haBound5 (by norm_num))
  have hBsAux : bs ≤ G^[9] g :=
    hbs ▸ add (add (up hGgaBound (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up hdNonneg (by norm_num)) (mul hgGrowth (up h0 (by norm_num)))
  have hRatio11 : G equalityExponent + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have hGrowthBaseBound : G equalityExponent + g + 2 ≤ G^[14] g := add (up hRatio11 le_rfl) (up two (by norm_num))
  have hGrowthSumBound : G equalityExponent + g + 2 + bs ≤ G^[15] g := add hGrowthBaseBound (up hBsAux (by norm_num))
  have hGrowthExtendedBound : G equalityExponent + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add hGrowthSumBound (up (mul (up two (by norm_num)) hB') (by norm_num))
  have hGrowthTotalBound : G equalityExponent + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add hGrowthExtendedBound (up (mul haBound5 (up h0 (by norm_num))) (by norm_num))
  have hMulLe41 : exists_parity_vector ≤ G^[18] g := hInW ▸ add hGrowthTotalBound (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have sampleDegrees : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have hFirstBound4 : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have hPeriod2 : d + (g + 3) ≤ G^[4] g := add (up hdNonneg (by norm_num)) sampleDegrees
  have hPeriod3 : d + (g + 3) + (g + 2) ≤ G^[5] g := add hPeriod2 (up hFirstBound4 (by norm_num))
  have hMonoLeft : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add hPeriod3 (up two (by norm_num))
  have hSmall : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add hMonoLeft (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up hSmall (by norm_num)) hMulLe41)
  exact (mul (app hN') (up hBsAux (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem combined_height_estimate2 {a d t g e exists_parity_vector : ℕ} {J γ GoodParams HasPlacementSize : ℝ} (ha : a =
    g * (d * t * g + 1))
    (hg : 0 < g) (hInW : 1 ≤ exists_parity_vector) (hIndexJ : 0 < J) (hx : (d * γ + 1 / g) * J ≤ GoodParams) :
    (d * (a * γ + t * g + e * (HasPlacementSize / J)) + 1 / exists_parity_vector) * J ≤ a * GoodParams + e * (d * HasPlacementSize) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hMulLe41 : (1 : ℝ) ≤ exists_parity_vector := by exact_mod_cast hInW
  have haAux : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have hLocAux : (d : ℝ) * (e * (HasPlacementSize / J)) * J = e * (d * HasPlacementSize) := by
    field_simp
  have hW : 1 / (exists_parity_vector : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem rho_pos_and_scaled_bounds {MainReduction3 bs G' ρ J onePlusLogAbsDiscriminant : ℝ} (hρ :
    1 ≤ MainReduction3 * ρ) (hGN : 1 ≤ MainReduction3) (hbs : 1 ≤ bs)
    (h : MainReduction3 * bs ≤ G') (hLD : 1 ≤ onePlusLogAbsDiscriminant) (hIndexJ : G' * onePlusLogAbsDiscriminant ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ onePlusLogAbsDiscriminant ≤ ρ * J ∧ bs ≤ ρ * J := by
  have hRhoPos : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hGN) (not_lt.mp hn)]
  have hGrowthAux12 : MainReduction3 ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans hGN) hbs).trans h
  have hG' : 1 ≤ G' := hGN.trans hGrowthAux12
  refine ⟨hRhoPos, (one_le_mul_of_one_le_of_one_le hG' hLD).trans hIndexJ, ?_, ?_⟩
  · calc onePlusLogAbsDiscriminant ≤ onePlusLogAbsDiscriminant * (MainReduction3 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hLD) hρ
      _ = MainReduction3 * onePlusLogAbsDiscriminant * ρ := by ring
      _ ≤ G' * onePlusLogAbsDiscriminant * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (MainReduction3 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = MainReduction3 * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * onePlusLogAbsDiscriminant * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') hLD
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.HeightArithmetic
