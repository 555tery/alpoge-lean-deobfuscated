/- Reading edition
Builds the elliptic curve family with A = −3(a²+ab+b²) and B = (a−b)(2a+b)(a+2b), whose
discriminant is −729(ab(a+b))², and turns curve counting bounds into abc inequalities.
-/

module

public import P.Consequences.C.ConditionalDiscriminantCountingBounds

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

def abcCurveA (a b : ℕ) : ℤ := -3 * ((a : ℤ) ^ 2 + a * b + b ^ 2)

def abcCurveB (a b : ℕ) : ℤ := ((a : ℤ) - b) * (2 * a + b) * (a + 2 * b)

theorem discriminant_abcCurve_eq (a b : ℕ) :
    discriminantForm (abcCurveA a b) (abcCurveB a b) = -729 * ((a * b * (a + b) : ℕ) : ℤ) ^ 2 := by
  simp only [discriminantForm, abcCurveA, abcCurveB]; push_cast; ring

theorem not_prime_dvd_rad_and_normForm {a b p : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (h1 : p ∣ a * b * (a + b)) (h2 : p ∣ a ^ 2 + a * b + b ^ 2) : False := by
  have key : p ∣ a ∧ p ∣ b := by
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
      · refine ⟨h1, hp.dvd_of_dvd_pow (n := 2) ?_⟩
        exact (Nat.dvd_add_right (by rw [sq, ← mul_add]; exact h1.mul_right _)).1 h2
      · refine ⟨hp.dvd_of_dvd_pow (n := 2) ?_, h1⟩
        rw [add_assoc] at h2
        exact (Nat.dvd_add_left (by rw [sq, ← add_mul]; exact h1.mul_left _)).1 h2
    · have ha : p ∣ a := by
        refine hp.dvd_of_dvd_pow (n := 2) ?_
        have : a ^ 2 + a * b + b ^ 2 = a ^ 2 + (a + b) * b := by ring
        rw [this] at h2
        exact (Nat.dvd_add_left (h1.mul_right _)).1 h2
      exact ⟨ha, (Nat.dvd_add_right ha).1 h1⟩
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h key.1 key.2)

theorem natAbs_abcCurveA (a b : ℕ) : (abcCurveA a b).natAbs = 3 * (a ^ 2 + a * b + b ^ 2) := by
  have : abcCurveA a b = -((3 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) := by
    simp only [abcCurveA]; push_cast; ring
  rw [this, Int.natAbs_neg, Int.natAbs_natCast]

theorem natAbs_discriminant_abcCurve (a b : ℕ) :
    (discriminantForm (abcCurveA a b) (abcCurveB a b)).natAbs = 729 * (a * b * (a + b)) ^ 2 := by
  rw [discriminant_abcCurve_eq]; simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_add_of_nonneg]

theorem abcCurve_fourthSixthPrimitive {a b : ℕ} (h : a.Coprime b) : IsMinimalPair (abcCurveA a b) (abcCurveB a b) := by
  rintro p hp ⟨h4, h6⟩
  have hD : (p : ℤ) ^ 12 ∣ discriminantForm (abcCurveA a b) (abcCurveB a b) := by
    unfold discriminantForm
    refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)
    · simpa [← pow_mul] using pow_dvd_pow_of_dvd h4 3
    · simpa [← pow_mul] using pow_dvd_pow_of_dvd h6 2
  have hD' : p ^ 12 ∣ 729 * (a * b * (a + b)) ^ 2 := by
    rw [← natAbs_discriminant_abcCurve]; exact Int.natCast_dvd.1 (by exact_mod_cast hD)
  have hA : p ^ 4 ∣ 3 * (a ^ 2 + a * b + b ^ 2) := by
    rw [← natAbs_abcCurveA]; exact Int.natCast_dvd.1 (by exact_mod_cast h4)
  have h2 := hp.two_le
  refine not_prime_dvd_rad_and_normForm hp h ?_ ?_
  · by_contra hn
    have hc : (p ^ 12).Coprime ((a * b * (a + b)) ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
    have := Nat.le_of_dvd (by norm_num) (hc.dvd_of_dvd_mul_right hD')
    have := Nat.pow_le_pow_left h2 12
    omega
  · by_contra hn
    have hc : (p ^ 4).Coprime (a ^ 2 + a * b + b ^ 2) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
    have := Nat.le_of_dvd (by norm_num) (hc.dvd_of_dvd_mul_right hA)
    have := Nat.pow_le_pow_left h2 4
    omega

theorem conductor_abcCurve_le_radical {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    conductorAwayFromTwoThree (abcCurveA a b) (abcCurveB a b) ≤ abcRadical (a * b * (a + b)) := by
  unfold conductorAwayFromTwoThree abcRadical
  have hmem : ∀ p ∈ ((discriminantForm (abcCurveA a b) (abcCurveB a b)).natAbs.primeFactors).filter (5 ≤ ·),
      p.Prime ∧ 5 ≤ p ∧ p ∣ a * b * (a + b) := by
    intro p hp
    rw [Finset.mem_filter, natAbs_discriminant_abcCurve] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    refine ⟨hpp, hp.2, ?_⟩
    rcases (Nat.Prime.dvd_mul hpp).1 (Nat.dvd_of_mem_primeFactors hp.1) with h1 | h1
    · have : p ∣ 3 := hpp.dvd_of_dvd_pow (n := 6) (by simpa using h1)
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact hpp.dvd_of_dvd_pow h1
  rw [Finset.prod_congr rfl (g := fun p => p)]
  · refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
    · intro p hp
      obtain ⟨h1, _, h3⟩ := hmem p hp
      exact Nat.mem_primeFactors.2 ⟨h1, h3, by positivity⟩
    · intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_le
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    have hnd : ¬ (p : ℤ) ∣ abcCurveA a b := by
      intro hd
      have hd' : p ∣ 3 * (a ^ 2 + a * b + b ^ 2) := by
        rw [← natAbs_abcCurveA]; exact Int.natCast_dvd.1 hd
      rcases (Nat.Prime.dvd_mul h1).1 hd' with h4 | h4
      · have := Nat.le_of_dvd (by norm_num) h4
        omega
      · exact not_prime_dvd_rad_and_normForm h1 h h3 h4
    simp [hnd]

theorem one_le_natural_radical4 (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_le

theorem abcCurve_isCounted {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (hNonzero : a ≠ b) :
    IsLargeHeightConductorPair (abcRadical (a * b * (a + b))) (((a + b : ℕ) : ℝ) ^ 6) (abcCurveA a b) (abcCurveB a b) := by
  refine ⟨abcCurve_fourthSixthPrimitive h, ?_, ?_, ?_, by exact_mod_cast conductor_abcCurve_le_radical ha hb h,
    ?_⟩
  · rw [← Int.natAbs_ne_zero, natAbs_abcCurveA]; positivity
  · unfold abcCurveB
    have : (a : ℤ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hNonzero)
    positivity
  · rw [← Int.natAbs_ne_zero, natAbs_discriminant_abcCurve]; positivity
  · have : (a + b) ^ 6 ≤ coefficientHeight (abcCurveA a b) (abcCurveB a b) := by
      refine le_trans ?_ (le_max_left _ _)
      rw [natAbs_abcCurveA, show (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 by ring]
      exact Nat.pow_le_pow_left (by nlinarith) 3
    exact_mod_cast this

theorem naturalInequality_of_count_bound {ε C : ℝ} (hε : 0 < ε)
    (h : ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, IsLargeHeightConductorPair X Z q.1 q.2) →
      (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)) : AbcInequalityAt ε (max C 2) := by
  rintro a b c ha hb hab rfl
  have hr : (1 : ℝ) ≤ abcRadical (a * b * (a + b)) := by exact_mod_cast one_le_natural_radical4 _
  have hr' : (1 : ℝ) ≤ (abcRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) := Real.one_le_rpow hr (by linarith)
  by_cases hNonzero : a = b
  · subst hNonzero
    have : a = 1 := by simpa using hab
    subst this
    have := le_max_right C 2
    push_cast at *
    nlinarith
  have hc : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
  have := h _ _ hr (one_le_pow₀ hc) {(abcCurveA a b, abcCurveB a b)} (by
    intro q hq; rw [Finset.mem_singleton.1 hq]; exact abcCurve_isCounted ha hb hab hNonzero)
  have e : (((a + b : ℕ) : ℝ) ^ 6) ^ (-(1 : ℝ) / 6) = ((a + b : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]; norm_num
  rw [e, Finset.card_singleton, Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
    one_mul] at this
  refine this.trans ?_
  gcongr
  exact le_max_left _ _

theorem normForm_cube_le_jHeight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    (a ^ 2 + a * b + b ^ 2) ^ 3 ≤ jInvariantHeight (abcCurveA a b) (abcCurveB a b) := by
  set P := a ^ 2 + a * b + b ^ 2 with hP
  set m := a * b * (a + b) with hm
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hj : jInvariant2 (abcCurveA a b) (abcCurveB a b) = 256 * (P : ℚ) ^ 3 / (m : ℚ) ^ 2 := by
    unfold jInvariant2
    rw [discriminant_abcCurve_eq, ← hm]
    simp only [abcCurveA, hP]
    push_cast
    field_simp
    ring
  have hcop : (P ^ 3).Coprime (m ^ 2) := Nat.Coprime.pow _ _
    (Nat.coprime_of_dvd fun p hp h1 h2 => not_prime_dvd_rad_and_normForm hp h h2 h1)
  set j := jInvariant2 (abcCurveA a b) (abcCurveB a b)
  have hpos : 0 < j := by rw [hj]; positivity
  have hn : 0 < j.num := Rat.num_pos.2 hpos
  have e : j.num.natAbs * m ^ 2 = P ^ 3 * (256 * j.den) := by
    have h1 : (j.num : ℚ) = j * j.den := by
      rw [mul_comm]; exact (Rat.den_mul_eq_num j).symm
    have h2 : ((j.num.natAbs : ℕ) : ℚ) = j.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    have : ((j.num.natAbs * m ^ 2 : ℕ) : ℚ) = ((P ^ 3 * (256 * j.den) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, h2, h1]
      nth_rewrite 1 [hj]
      push_cast
      field_simp
    exact_mod_cast this
  have hd : P ^ 3 ∣ j.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨_, e⟩
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 hn.ne') hd).trans (le_max_left _ _)

theorem naturalInequality_of_jHeight_count_bound {ε C : ℝ}
    (h : ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
      (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
        (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (jInvariantHeight q.1 q.2 : ℝ)) →
      (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)) : AbcInequalityAt ε (2 * C) := by
  rintro a b c ha hb hab rfl
  have hr : (1 : ℝ) ≤ abcRadical (a * b * (a + b)) := by exact_mod_cast one_le_natural_radical4 _
  have hc : (2 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + b)
  have hc' : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) / 2 := by linarith
  have := h _ _ hr (one_le_pow₀ (n := 6) hc') {(abcCurveA a b, abcCurveB a b)} (by
    intro q hq
    rw [Finset.mem_singleton.1 hq]
    refine ⟨abcCurve_fourthSixthPrimitive hab, ?_, by exact_mod_cast conductor_abcCurve_le_radical ha hb hab,
      ?_⟩
    · rw [← Int.natAbs_ne_zero, natAbs_discriminant_abcCurve]; positivity
    · have h1 : (((a ^ 2 + a * b + b ^ 2) ^ 3 : ℕ) : ℝ) ≤ jInvariantHeight (abcCurveA a b) (abcCurveB a b) := by
        exact_mod_cast normForm_cube_le_jHeight ha hb hab
      refine le_trans ?_ h1
      push_cast
      rw [show (((a : ℝ) + b) / 2) ^ 6 = ((((a : ℝ) + b) / 2) ^ 2) ^ 3 by ring]
      gcongr
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), (by positivity : (0 : ℝ) ≤ a * b)])
  have e : ((((a + b : ℕ) : ℝ) / 2) ^ 6) ^ (-(1 : ℝ) / 6) = (((a + b : ℕ) : ℝ) / 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]; norm_num
  rw [e, Finset.card_singleton, Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
    one_mul] at this
  linarith

end ArithmeticResults.DiscriminantCounting
