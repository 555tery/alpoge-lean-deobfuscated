/- Reading edition
Combines prime power root counts with interval residue class estimates to bound
contributions from primes above z satisfying pz ≤ H and avoiding the Bézout constant.
-/

module
public import P.Consequences.P.PowerFreeDensityImplicationChain

public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private lemma card_Ioc_modEq_le (a v : ℤ) (H q : ℕ) (hq : 0 < q) :
    (#{m ∈ Ioc a (a + H) | m ≡ v [ZMOD q]} : ℝ) ≤ H / q + 1 := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h := Int.Ioc_filter_modEq_card a (a + H) hq' v
  have key : (((#{m ∈ Ioc a (a + H) | m ≡ v [ZMOD q]} : ℕ) : ℤ) : ℚ) ≤ (H : ℚ) / q + 1 := by
    rw [h, Int.cast_max, Int.cast_zero]
    refine max_le ?_ (by positivity)
    have h1 := Int.floor_le ((((a + H : ℤ) : ℚ) - v) / ((q : ℤ) : ℚ))
    have h2 := Int.lt_floor_add_one (((a : ℚ) - v) / ((q : ℤ) : ℚ))
    have h3 : (((a + H : ℤ) : ℚ) - v) / ((q : ℤ) : ℚ) - ((a : ℚ) - v) / ((q : ℤ) : ℚ) = H / q := by
      push_cast
      field_simp
      ring
    push_cast at h1 h2 h3 ⊢
    linarith
  have hKey7 : ((#{m ∈ Ioc a (a + H) | m ≡ v [ZMOD q]} : ℕ) : ℚ) ≤ (H : ℚ) / q + 1 := by
    exact_mod_cast key
  have : (((#{m ∈ Ioc a (a + H) | m ≡ v [ZMOD q]} : ℕ) : ℚ) : ℝ) ≤ (((H : ℚ) / q + 1 : ℚ) : ℝ) :=
    by exact_mod_cast hKey7
  push_cast at this
  exact this

private lemma dvd_eval_iff_dvd_eval_emod (f : ℤ[X]) (q : ℤ) (m : ℤ) :
    q ∣ f.eval m ↔ q ∣ f.eval (m % q) := by
  have hd : q ∣ m - m % q := ⟨m / q, by rw [Int.emod_def]; ring⟩
  have hs : q ∣ f.eval m - f.eval (m % q) := hd.trans (sub_dvd_eval_sub m (m % q) f)
  exact ⟨fun h => by simpa using dvd_sub h hs, fun h => by simpa using dvd_add hs h⟩

private lemma card_dvd_eval_Ioc_le (f : ℤ[X]) (a : ℤ) (H q : ℕ) (hq : 0 < q) :
    (#{m ∈ Ioc a (a + H) | (q : ℤ) ∣ f.eval m} : ℝ) ≤
      residueRootCount f q * (H / q + 1) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set R := {r ∈ range q | (q : ℤ) ∣ f.eval ((r : ℕ) : ℤ)} with hR
  have hsub : {m ∈ Ioc a (a + H) | (q : ℤ) ∣ f.eval m} ⊆
      R.biUnion (fun r => {m ∈ Ioc a (a + H) | m ≡ (r : ℤ) [ZMOD q]}) := by
    intro m hm
    rw [mem_filter] at hm
    have h0 : 0 ≤ m % q := Int.emod_nonneg _ hq'.ne'
    have hlt : m % q < q := Int.emod_lt_of_pos _ hq'
    have hr : (((m % q).toNat : ℕ) : ℤ) = m % q := Int.toNat_of_nonneg h0
    rw [mem_biUnion]
    refine ⟨(m % q).toNat, ?_, ?_⟩
    · rw [hR, mem_filter, mem_range, hr]
      refine ⟨?_, (dvd_eval_iff_dvd_eval_emod f q m).1 hm.2⟩
      have : (((m % q).toNat : ℕ) : ℤ) < q := by rw [hr]; exact hlt
      exact_mod_cast this
    · rw [mem_filter]
      refine ⟨hm.1, ?_⟩
      change m % q = _ % q
      rw [hr, Int.emod_emod]
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hCardLe8 : (#{m ∈ Ioc a (a + H) | (q : ℤ) ∣ f.eval m} : ℝ) ≤
      ∑ r ∈ R, (#{m ∈ Ioc a (a + H) | m ≡ (r : ℤ) [ZMOD q]} : ℝ) := by
    exact_mod_cast hcard
  calc (#{m ∈ Ioc a (a + H) | (q : ℤ) ∣ f.eval m} : ℝ)
      ≤ ∑ r ∈ R, (#{m ∈ Ioc a (a + H) | m ≡ (r : ℤ) [ZMOD q]} : ℝ) := hCardLe8
    _ ≤ ∑ _r ∈ R, ((H : ℝ) / q + 1) :=
        sum_le_sum fun r _ => card_Ioc_modEq_le a r H q hq
    _ = residueRootCount f q * (H / q + 1) := by
        rw [sum_const, nsmul_eq_mul, residueRootCount]

private lemma card_le_div_of_mul_le (H z : ℕ) (hz : 1 ≤ z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p * z ≤ H) : (#P : ℝ) ≤ H / z := by
  have hsub : P ⊆ Ioc 0 (H / z) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hP p hp
    rw [mem_Ioc]
    exact ⟨h1, (Nat.le_div_iff_mul_le hz).2 h2⟩
  have h := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  calc (#P : ℝ) ≤ ((H / z : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ H / z := Nat.cast_div_le

open scoped Classical in
theorem middle_prime_bound_of_root_count : MediumPrimeBoundOfRootCount2 := by
  intro hroots f u v D hD a H z hz
  set P := (range (H + 1)).filter
    (fun p => p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D) with hP
  have hsub : {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      P.biUnion (fun p => {m ∈ Ioc a (a + H) | ((p ^ 2 : ℕ) : ℤ) ∣ f.eval m}) := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨hIntegralAux, p, hp, hFAux6, hpz, hpAux, hdvd⟩ := hm
    rw [mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hP, mem_filter, mem_range]
      exact ⟨by nlinarith, hp, hFAux6, hpz, hpAux⟩
    · rw [mem_filter]
      exact ⟨hIntegralAux, by push_cast; exact hdvd⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hCardLe8 : (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤
      ∑ p ∈ P, (#{m ∈ Ioc a (a + H) | ((p ^ 2 : ℕ) : ℤ) ∣ f.eval m} : ℝ) := by
    exact_mod_cast hcard
  have hmem : ∀ p ∈ P, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D := fun p hp =>
    (mem_filter.1 hp).2
  have hPointwise : ∀ p ∈ P, (#{m ∈ Ioc a (a + H) | ((p ^ 2 : ℕ) : ℤ) ∣ f.eval m} : ℝ) ≤
      f.natDegree * (H * ((p : ℝ) ^ 2)⁻¹ + 1) := by
    intro p hp
    obtain ⟨hpr, -, -, hpAux⟩ := hmem p hp
    have hq : 0 < p ^ 2 := pow_pos hpr.pos 2
    have h1 := card_dvd_eval_Ioc_le f a H (p ^ 2) hq
    have h2 : (residueRootCount f (p ^ 2) : ℝ) ≤ f.natDegree := by
      exact_mod_cast hroots f u v D p 2 hpr (by norm_num) hD hpAux
    have h3 : (0 : ℝ) ≤ H / ((p ^ 2 : ℕ) : ℝ) + 1 := by positivity
    calc _ ≤ _ := h1
      _ ≤ f.natDegree * (H / ((p ^ 2 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by push_cast; rw [div_eq_mul_inv]
  have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / z := by
    have hPSubset : P ⊆ Ioo z (H + 1) := by
      intro p hp
      have hp' := mem_filter.1 hp
      rw [mem_Ioo]
      exact ⟨hp'.2.2.1, Nat.lt_succ_of_le (mem_range_succ_iff.1 hp'.1)⟩
    have hzStep : (0 : ℝ) < z := by exact_mod_cast hz
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo z (H + 1), ((i : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hPSubset fun _ _ _ => by positivity
      _ ≤ 2 / (z + 1) := sum_Ioo_inv_sq_le z (H + 1)
      _ ≤ 2 / z := by gcongr; linarith
  have hnum : (#P : ℝ) ≤ H / z := card_le_div_of_mul_le H z hz P fun p hp =>
    ⟨(hmem p hp).1.pos, (hmem p hp).2.2.1⟩
  have hd : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  calc _ ≤ _ := hCardLe8
    _ ≤ ∑ p ∈ P, (f.natDegree : ℝ) * (H * ((p : ℝ) ^ 2)⁻¹ + 1) := sum_le_sum hPointwise
    _ = f.natDegree * (H * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ + #P) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ f.natDegree * (H * (2 / z) + H / z) := by
        gcongr
    _ = 3 * f.natDegree * H / z := by ring

end ArithmeticResults.PolynomialSieveBounds
