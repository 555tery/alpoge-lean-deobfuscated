/- Reading edition
Derives explicit monotone bounds for both bases and lengths of equal geometric sums from
radical inequalities when n ≥ 4 or when n = 3 and m ≥ 6.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial StatementData

private lemma natural_radical_pos3 (a : ℕ) : 0 < abcRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natural_radical_le_self2 {a : ℕ} (ha : 0 < a) : abcRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma natural_radical_mul_le2 (a b : ℕ) : abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (natural_radical_pos3 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (natural_radical_pos3 a)
  unfold abcRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma radical_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : abcRadical a ≤ abcRadical b :=
  Nat.le_of_dvd (natural_radical_pos3 b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

private lemma radical_pow_le_base {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : abcRadical (a ^ k) ≤ a := by
  unfold abcRadical
  rw [Nat.primeFactors_pow a hk]
  exact natural_radical_le_self2 ha

private lemma radical_mul_pow_le_mul {u v k : ℕ} (hu : 0 < u) (hWitness : 0 < v) (hk : k ≠ 0) :
    abcRadical (u * v ^ k) ≤ u * v :=
  (natural_radical_mul_le2 _ _).trans (Nat.mul_le_mul (natural_radical_le_self2 hu) (radical_pow_le_base hWitness hk))

private lemma twentieth_power_radical_bound {K : ℕ} (hK : AbcInequalityAt (1 / 20) K) : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ K ^ 20 * (abcRadical A * B * abcRadical C) ^ 21 := by
  intro A B C hA hB hC
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a, hAa⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b, hBb⟩ := Nat.gcd_dvd_right A B
  set g := Nat.gcd A B with hg
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
    rwa [← hg, hAa, hBb, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hAa ▸ hA)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hBb ▸ hB)
  have hCAux : C = g * (a + b) := by rw [← hC, hAa, hBb, mul_add]
  have h := hK a b (a + b) ha hb hcop rfl
  set r : ℝ := (abcRadical (a * b * (a + b)) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast Nat.add_pos_left ha b
  have hPow20 : ((a + b : ℕ) : ℝ) ^ 20 ≤ (K : ℝ) ^ 20 * r ^ 21 := by
    calc ((a + b : ℕ) : ℝ) ^ 20 ≤ ((K : ℝ) * r ^ (1 + 1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hc0.le h 20
      _ = (K : ℝ) ^ 20 * r ^ 21 := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0]
        norm_num
  have hR : abcRadical (a * b * (a + b)) ≤ abcRadical A * b * abcRadical C := by
    calc abcRadical (a * b * (a + b)) ≤ abcRadical a * abcRadical b * abcRadical (a + b) :=
          (natural_radical_mul_le2 _ _).trans (Nat.mul_le_mul_right _ (natural_radical_mul_le2 _ _))
      _ ≤ abcRadical A * b * abcRadical C := by
          gcongr
          · exact radical_le_of_dvd ⟨g, by rw [hAa, mul_comm]⟩ hA.ne'
          · exact natural_radical_le_self2 hb
          · exact radical_le_of_dvd ⟨g, by rw [hCAux, mul_comm]⟩ (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have key : ((C ^ 20 : ℕ) : ℝ) ≤ ((K ^ 20 * (abcRadical A * B * abcRadical C) ^ 21 : ℕ) : ℝ) := by
    calc ((C ^ 20 : ℕ) : ℝ) = (g : ℝ) ^ 20 * ((a + b : ℕ) : ℝ) ^ 20 := by rw [hCAux]; push_cast; ring
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * r ^ 21) := by gcongr
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * ((abcRadical A * b * abcRadical C : ℕ) : ℝ) ^ 21) := by
          gcongr
          rw [hr]; exact_mod_cast hR
      _ ≤ (g : ℝ) ^ 21 * ((K : ℝ) ^ 20 * ((abcRadical A * b * abcRadical C : ℕ) : ℝ) ^ 21) := by
          gcongr
          norm_num
      _ = ((K ^ 20 * (abcRadical A * B * abcRadical C) ^ 21 : ℕ) : ℝ) := by rw [hBb]; push_cast; ring
  exact_mod_cast key

private lemma pow_le_of_cancel_common_pow {b f k Q : ℕ} (hb : 1 ≤ b) (h : b ^ (f + k) ≤ Q * b ^ f) : b ^ k ≤ Q := by
  rw [pow_add, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma exponent_lt_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k < b ^ k :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb k)

private lemma geom_sum_mul_pred_add_one {x a : ℕ} (ha : x = a + 1) (k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * a + 1 = x ^ k := by
  subst ha; exact geom_sum_mul_add a k

private lemma pow_le_geom_sum {x i k : ℕ} (hi : i < k) : x ^ i ≤ ∑ j ∈ Finset.range k, x ^ j :=
  Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

def longSumBound (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

private lemma long_sum_bound_mono {P P' : ℕ} (h : P ≤ P') :
    longSumBound P ≤ longSumBound P' := by
  unfold longSumBound
  gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma equal_geom_sum_bound_of_four_le {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (abcRadical A * B * abcRadical C) ^ 21) {x y m n : ℕ} (hs : IsEqualGeometricSumSolution x y m n) (hn : 4 ≤ n) :
    x ≤ longSumBound (M * 2 ^ 42) ∧ y ≤ longSumBound (M * 2 ^ 42) ∧
      m ≤ longSumBound (M * 2 ^ 42) ∧
      n ≤ longSumBound (M * 2 ^ 42) := by
  unfold longSumBound
  obtain ⟨hx2, hxy, -, hnm, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨d, hy⟩ : ∃ d, y = a + d + 1 := ⟨y - x, by omega⟩
  have hA7 : 1 ≤ a := by omega
  have hBasicBound : 1 ≤ d := by omega
  set S := ∑ i ∈ Finset.range n, y ^ i with hS
  have hxS : S * a + 1 = x ^ m := by rw [← hsum]; exact geom_sum_mul_pred_add_one ha m
  have hyS : S * (a + d) + 1 = y ^ n := geom_sum_mul_pred_add_one (by rw [hy]) n
  have hAC : a * y ^ n + d = (a + d) * x ^ m := by rw [← hxS, ← hyS]; ring
  have habc := hM (a * y ^ n) d ((a + d) * x ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega) hAC
  have hR : abcRadical (a * y ^ n) * d * abcRadical ((a + d) * x ^ m) ≤ (2 * a) ^ 2 * y ^ 3 := by
    calc abcRadical (a * y ^ n) * d * abcRadical ((a + d) * x ^ m) ≤ (a * y) * d * ((a + d) * x) := by
          gcongr
          · exact radical_mul_pow_le_mul (by omega) (by omega) (by omega)
          · exact radical_mul_pow_le_mul (by omega) (by omega) (by omega)
      _ ≤ (2 * a) * y * y * (y * (2 * a)) := by gcongr <;> omega
      _ = (2 * a) ^ 2 * y ^ 3 := by ring
  have hC : a * y ^ n ≤ (a + d) * x ^ m := by rw [← hAC]; exact Nat.le_add_right _ _
  have bound_of_unique_normalized_point : (a * y ^ n) ^ 20 ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 :=
    (Nat.pow_le_pow_left hC 20).trans (habc.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hR 21)))
  have hGDivSub : y ^ (20 * n) ≤ M * 2 ^ 42 * (a ^ 22 * y ^ 63) := by
    have : a ^ 20 * y ^ (20 * n) ≤ a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by
      calc a ^ 20 * y ^ (20 * n) = (a * y ^ n) ^ 20 := by ring
        _ ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 := bound_of_unique_normalized_point
        _ = a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by ring
    exact le_of_mul_le_mul_left this (pow_pos hA7 20)
  generalize M * 2 ^ 42 = P at hGDivSub ⊢
  have hEstimate52 : y ^ (20 * n) ≤ P * y ^ 85 := by
    refine hGDivSub.trans ?_
    have : a ^ 22 ≤ y ^ 22 := Nat.pow_le_pow_left (by omega) 22
    calc P * (a ^ 22 * y ^ 63) ≤ P * (y ^ 22 * y ^ 63) := by gcongr
      _ = P * y ^ 85 := by ring
  have hnN : n ≤ 85 + P := by
    by_contra h
    have h1 : y ^ (85 + (P + 1)) ≤ P * y ^ 85 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hEstimate52
    have h2 : P + 1 ≤ y ^ (P + 1) := (exponent_lt_pow (by omega) _).le
    rw [pow_add] at h1
    have h3 : y ^ 85 * (P + 1) ≤ y ^ 85 * y ^ (P + 1) := Nat.mul_le_mul_left _ h2
    have h4 : 0 < y ^ 85 := pow_pos (by omega) _
    nlinarith
  have hPowLeSum : x ^ n ≤ S := by rw [← hsum]; exact pow_le_geom_sum hnm
  have hRatioLe5 : x ^ n * y ≤ 2 * y ^ n := by
    have h1 : S * y ≤ 2 * (S * (a + d)) := by
      rw [hy]
      have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
      nlinarith
    calc x ^ n * y ≤ S * y := Nat.mul_le_mul_right _ hPowLeSum
      _ ≤ 2 * (S * (a + d)) := h1
      _ ≤ 2 * y ^ n := by omega
  have hyAux2 : y ≤ 2 ^ 22 * (P) ^ n := by
    have hEstimate12 : y ^ (85 * n) * y ≤ y ^ (20 * n * n + 22) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hRelBound : y ^ (20 * n * n + 22) ≤ y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by
      calc y ^ (20 * n * n + 22) = (y ^ (20 * n)) ^ n * y ^ 22 := by ring
        _ ≤ (P * (a ^ 22 * y ^ 63)) ^ n * y ^ 22 := by gcongr
        _ = (P) ^ n * y ^ (63 * n) * ((a ^ n) ^ 22 * y ^ 22) := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * ((x ^ n) ^ 22 * y ^ 22) := by
            gcongr; omega
        _ = (P) ^ n * y ^ (63 * n) * (x ^ n * y) ^ 22 := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * (2 * y ^ n) ^ 22 := by gcongr
        _ = y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by ring
    exact le_of_mul_le_mul_left (hEstimate12.trans hRelBound) (pow_pos (by omega) _)
  have hMemFilter : y ≤ 2 ^ 22 * (P + 1) ^ (85 + P) := by
    refine hyAux2.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hnN)
  have hPowLeS : x ^ (m - 1) ≤ S := by rw [← hsum]; exact pow_le_geom_sum (by omega)
  have hSum7 : S ≤ y ^ n := by
    have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
    omega
  have hyAux3 : y ^ n ≤ (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) :=
    (Nat.pow_le_pow_left hMemFilter n).trans (Nat.pow_le_pow_right (by omega) hnN)
  have hm : m - 1 < x ^ (m - 1) := exponent_lt_pow hx2 _
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma sum_range_three_pow (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

def threeTermSumBound (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

private lemma three_term_sum_bound_succ_mono {M M' : ℕ} (h : M ≤ M') :
    threeTermSumBound (M + 1) ≤ threeTermSumBound (M' + 1) := by
  unfold threeTermSumBound
  gcongr
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma equal_geom_sum_bound_of_three {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (abcRadical A * B * abcRadical C) ^ 21) {x y m n : ℕ} (hs : IsEqualGeometricSumSolution x y m n) (hn : n = 3)
    (hm : 6 ≤ m) :
    x ≤ threeTermSumBound M ∧ y ≤ threeTermSumBound M ∧ m ≤ threeTermSumBound M ∧
      n ≤ threeTermSumBound M := by
  unfold threeTermSumBound
  subst hn
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  have hA7 : 1 ≤ a := by omega
  have hxS : (1 + y + y ^ 2) * a + 1 = x ^ m := by rw [← sum_range_three_pow, ← hsum]; exact geom_sum_mul_pred_add_one ha m
  have auxiliaryBlockCompatibility : a * (2 * y + 1) ^ 2 + (3 * x + 1) = 4 * x ^ m := by rw [← hxS, ha]; ring
  have habc := hM (a * (2 * y + 1) ^ 2) (3 * x + 1) (4 * x ^ m) (by positivity) (by omega) auxiliaryBlockCompatibility
  have hR : abcRadical (a * (2 * y + 1) ^ 2) * (3 * x + 1) * abcRadical (4 * x ^ m) ≤
      a * (2 * y + 1) * (3 * x + 1) * (4 * x) := by
    have h1 := radical_mul_pow_le_mul (u := a) (v := 2 * y + 1) (k := 2) (by omega) (by omega) (by omega)
    have h2 := radical_mul_pow_le_mul (u := 4) (v := x) (k := m) (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hsq : (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 ≤ 1024 * x ^ (m + 5) := by
    have hDataZ : a * (2 * y + 1) ^ 2 ≤ 4 * x ^ m := by omega
    calc (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 =
        a * (a * (2 * y + 1) ^ 2) * (3 * x + 1) ^ 2 * (16 * x ^ 2) := by ring
      _ ≤ x * (4 * x ^ m) * (4 * x) ^ 2 * (16 * x ^ 2) := by gcongr <;> omega
      _ = 1024 * x ^ (m + 5) := by ring
  have key : x ^ (21 * m + 105 + (19 * m - 105)) ≤ M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by
    have e : 21 * m + 105 + (19 * m - 105) = 40 * m := by omega
    rw [e]
    calc x ^ (40 * m) ≤ 4 ^ 40 * x ^ (40 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = ((4 * x ^ m) ^ 20) ^ 2 := by ring
      _ ≤ (M * (abcRadical (a * (2 * y + 1) ^ 2) * (3 * x + 1) * abcRadical (4 * x ^ m)) ^ 21) ^ 2 := by gcongr
      _ ≤ (M * (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 21) ^ 2 := by gcongr
      _ = M ^ 2 * ((a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ M ^ 2 * (1024 * x ^ (m + 5)) ^ 21 := by gcongr
      _ = M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by ring
  have hk := pow_le_of_cancel_common_pow (by omega) key
  have hxQ : x ≤ M ^ 2 * 1024 ^ 21 := (le_self_pow (by omega) (by omega)).trans hk
  have hQBound2 : 19 * m - 105 < M ^ 2 * 1024 ^ 21 := (exponent_lt_pow hx2 _).trans_le hk
  have hxm : x ^ m ≤ (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) :=
    (Nat.pow_le_pow_left hxQ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hy : y ≤ 4 * x ^ m := by
    have : 2 * y + 1 ≤ (2 * y + 1) ^ 2 := le_self_pow (by omega) (by omega)
    have : (2 * y + 1) ^ 2 ≤ a * (2 * y + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

def equalGeometricSumBound (K : ℕ → ℕ) : ℕ :=
  max (longSumBound ((K 19 ^ 20 + 1) * 2 ^ 42)) (threeTermSumBound (K 19 ^ 20 + 1))

theorem equal_geometric_sum_parameters_le {K : ℕ → ℕ} (hK : ∀ t : ℕ, AbcInequalityAt (1 / ((t : ℝ) + 1)) (K t)) {x y m n : ℕ}
    (hs : IsEqualGeometricSumSolution x y m n) (hn : 4 ≤ n ∨ (n = 3 ∧ 6 ≤ m)) :
    x ≤ equalGeometricSumBound K ∧ y ≤ equalGeometricSumBound K ∧ m ≤ equalGeometricSumBound K ∧
      n ≤ equalGeometricSumBound K := by
  have e : (1 : ℝ) / (((19 : ℕ) : ℝ) + 1) = 1 / 20 := by norm_num
  have hPow20 := hK 19
  rw [e] at hPow20
  have hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
      C ^ 20 ≤ (K 19 ^ 20 + 1) * (abcRadical A * B * abcRadical C) ^ 21 :=
    fun A B C hA hB hC => (twentieth_power_radical_bound hPow20 A B C hA hB hC).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold equalGeometricSumBound
  rcases hn with hn | ⟨hn, hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := equal_geom_sum_bound_of_four_le hM hs hn
    exact ⟨le_max_of_le_left h1, le_max_of_le_left h2, le_max_of_le_left h3, le_max_of_le_left h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := equal_geom_sum_bound_of_three hM hs hn hm
    exact ⟨le_max_of_le_right h1, le_max_of_le_right h2, le_max_of_le_right h3, le_max_of_le_right h4⟩

theorem equal_geometric_sum_bound_mono {K K' : ℕ → ℕ} (h : ∀ t, K t ≤ K' t) :
    equalGeometricSumBound K ≤ equalGeometricSumBound K' := by
  have hPow19 : K 19 ^ 20 ≤ K' 19 ^ 20 := Nat.pow_le_pow_left (h 19) 20
  exact max_le_max (long_sum_bound_mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ hPow19)))
    (three_term_sum_bound_succ_mono hPow19)

end ArithmeticResults
