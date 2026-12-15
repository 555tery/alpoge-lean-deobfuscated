/- Reading edition
Combines Bézout and prime power root bounds to give an explicit lower bound for the
polynomial Euler product when every prime admits a locally admissible value.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private def powerFreeLocalFactor (f : ℤ[X]) (k p : ℕ) : ℝ :=
  1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k

private def partialPowerFreeProduct (f : ℤ[X]) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, powerFreeLocalFactor f k p

private theorem power_free_density_eq_iInf (f : ℤ[X]) (k : ℕ) :
    powerFreeDensity2 f k = ⨅ z : ℕ, partialPowerFreeProduct f k z := rfl

private theorem root_count_le_modulus (f : ℤ[X]) (q : ℕ) : residueRootCount f q ≤ q := by
  unfold residueRootCount
  exact (card_filter_le _ _).trans (card_range q).le

private theorem root_ratio_mem_unit_interval (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ∧
      (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).2 ?_⟩
  have := root_count_le_modulus f (p ^ k)
  exact_mod_cast this

private theorem power_free_local_factor_nonneg (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ powerFreeLocalFactor f k p :=
  sub_nonneg.2 (root_ratio_mem_unit_interval f k hp).2

private theorem power_free_local_factor_le_one (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    powerFreeLocalFactor f k p ≤ 1 :=
  sub_le_self _ (root_ratio_mem_unit_interval f k hp).1

private theorem root_count_lt_of_local_witness (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : residueRootCount f (p ^ k) < p ^ k := by
  obtain ⟨m, hm⟩ := h
  have hq : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  set q : ℤ := ((p ^ k : ℕ) : ℤ) with hqDef2
  have hr0 : 0 ≤ m % q := Int.emod_nonneg m hq.ne'
  have hrq : m % q < q := Int.emod_lt_of_pos m hq
  have hNotDvd2 : ¬ q ∣ f.eval (m % q) := by
    intro hd
    have h1 : q ∣ m - m % q := (Int.mod_modEq m q).dvd
    have h2 : q ∣ f.eval m - f.eval (m % q) := h1.trans (sub_dvd_eval_sub m (m % q) f)
    have h3 := dvd_add h2 hd
    rw [sub_add_cancel] at h3
    exact hm (by rw [hqDef2, Nat.cast_pow] at h3; exact h3)
  unfold residueRootCount
  refine (card_lt_card (filter_ssubset.2 ⟨(m % q).toNat, ?_, ?_⟩)).trans_eq (card_range _)
  · rw [mem_range]; omega
  · rw [Int.toNat_of_nonneg hr0]; exact hNotDvd2

private theorem inv_prime_pow_le_local_factor (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) : ((p : ℝ) ^ k)⁻¹ ≤ powerFreeLocalFactor f k p := by
  have hlt := root_count_lt_of_local_witness f k hp h
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hle : (residueRootCount f (p ^ k) : ℝ) + 1 ≤ (p : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  unfold powerFreeLocalFactor
  rw [inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
  linarith

private theorem root_ratio_le_mul_inv_sq (f : ℤ[X]) {k p r : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hr : residueRootCount f (p ^ k) ≤ r) :
    (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ r * ((p : ℝ) ^ 2)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  rw [← div_eq_mul_inv]
  calc (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ (r : ℝ) / (p : ℝ) ^ k := by
        gcongr
    _ ≤ (r : ℝ) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp2 hpk

private theorem one_sub_sum_le_prod_one_sub (s : Finset ℕ) (x : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  revert h0 h1
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih h0 h1
  rw [sum_insert ha, prod_insert ha]
  have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
  have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
    (fun i hi => h1 i (mem_insert_of_mem hi))
  have ha0 := h0 a (mem_insert_self a s)
  have hA7 := h1 a (mem_insert_self a s)
  nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hA7), mul_nonneg ha0 hs0]

private theorem partial_product_antitone (f : ℤ[X]) (k : ℕ) {z w : ℕ} (h : z ≤ w) :
    partialPowerFreeProduct f k w ≤ partialPowerFreeProduct f k z := by
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ (range (w + 1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  unfold partialPowerFreeProduct
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp => ?_) (prod_le_one₀ (fun p hp => ?_)
    fun p hp => ?_)
  · exact power_free_local_factor_nonneg f k (mem_filter.1 hp).2
  · exact power_free_local_factor_nonneg f k (mem_filter.1 (mem_sdiff.1 hp).1).2
  · exact power_free_local_factor_le_one f k (mem_filter.1 (mem_sdiff.1 hp).1).2

private theorem inv_four_pow_le_partial_product (f : ℤ[X]) (k N : ℕ)
    (imported_bound_spec : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) :
    ((4 : ℝ) ^ (k * N))⁻¹ ≤ partialPowerFreeProduct f k N := by
  have hprim : ((primorial N : ℕ) : ℝ) ^ k ≤ (4 : ℝ) ^ (k * N) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast primorial_le_four_pow N
  have hPos33 : (0 : ℝ) < ((primorial N : ℕ) : ℝ) ^ k := by
    have := primorial_pos N
    positivity
  calc ((4 : ℝ) ^ (k * N))⁻¹ ≤ (((primorial N : ℕ) : ℝ) ^ k)⁻¹ := inv_anti₀ hPos33 hprim
    _ = ∏ p ∈ (range (N + 1)).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹ := by
      rw [primorial, Nat.cast_prod, ← prod_pow, prod_inv_distrib]
    _ ≤ partialPowerFreeProduct f k N :=
      prod_le_prod₀ (fun p _ => by positivity)
        fun p hp => inv_prime_pow_le_local_factor f k (mem_filter.1 hp).2
          (imported_bound_spec p (mem_filter.1 hp).2)

private theorem one_le_coeff_bound_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) : 1 ≤ H := by
  have h1 : (1 : ℤ) ≤ |f.coeff f.natDegree| :=
    Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have h2 := h1.trans (hH f.natDegree)
  exact_mod_cast h2

private theorem two_mul_degree_add_one_le_bezout_bound (d : ℕ) {H : ℕ} (hH : 1 ≤ H) : 2 * d + 1 ≤ univariateBezoutBound d H := by
  unfold univariateBezoutBound
  have h1 : 2 * d + 1 ≤ (2 * d + 1) * ((d + 1) * H) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos d) hH)
  exact h1.trans (Nat.le_self_pow (by omega) _)

theorem density_lower_bound_of_bezout_roots : DensityLowerBoundFromBezoutAndRoots := by
  intro hB hR f hf H hH k hk imported_bound_spec
  obtain ⟨u, v, D, hD, hDBound2, hUV⟩ := hB f hf H hH
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  have hOneLeH : 1 ≤ H := one_le_coeff_bound_of_ne_zero hfNe hH
  set r := f.natDegree
  set N := densityPrimeCutoff r H with hN
  have hBezout := two_mul_degree_add_one_le_bezout_bound r hOneLeH
  have hNatAbsLe : D.natAbs ≤ univariateBezoutBound r H := by
    rw [Int.abs_eq_natAbs] at hDBound2
    exact_mod_cast hDBound2
  have hDN : D.natAbs < N := by
    rw [hN]; unfold densityPrimeCutoff; omega
  have hrN : 4 * r ≤ N + 1 := by
    rw [hN]; unfold densityPrimeCutoff; omega
  have hA := inv_four_pow_le_partial_product f k N imported_bound_spec
  have hbound : ∀ z, partialPowerFreeProduct f k N / 2 ≤ partialPowerFreeProduct f k z := by
    intro z
    refine le_trans ?_ (partial_product_antitone f k (le_max_left z N))
    set w := max z N with hw
    set T := ((range (w + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ N) with hT
    have hsplit : partialPowerFreeProduct f k w =
        partialPowerFreeProduct f k N * ∏ p ∈ T, powerFreeLocalFactor f k p := by
      have hwAux : N ≤ w := le_max_right z N
      unfold partialPowerFreeProduct
      rw [← prod_filter_mul_prod_filter_not ((range (w + 1)).filter Nat.Prime)
        (fun p => p ≤ N)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hNotDvd⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hNotDvd, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    have hPrimeRange : ∀ p ∈ T, p.Prime ∧ N < p ∧ p < w + 1 := by
      intro p hp
      rw [hT, mem_filter, mem_filter, mem_range] at hp
      exact ⟨hp.1.2, by omega, hp.1.1⟩
    have hDivBound : ∀ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤
        r * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨hpp, hNotDvd, _⟩ := hPrimeRange p hp
      have hpAux : ¬ (p : ℤ) ∣ D := by
        intro hd
        have := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.ofNat_dvd_left.1 hd)
        omega
      exact root_ratio_le_mul_inv_sq f hk hpp (hR f u v D p k hpp (by omega) hUV hpAux)
    have hsum : ∑ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k ≤ 1 / 2 := by
      calc ∑ p ∈ T, (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k
          ≤ ∑ p ∈ T, (r : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hDivBound
        _ ≤ ∑ i ∈ Ioo N (w + 1), (r : ℝ) * ((i : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun i _ _ => by positivity
          obtain ⟨_, h1, h2⟩ := hPrimeRange p hp
          exact mem_Ioo.2 ⟨h1, h2⟩
        _ = (r : ℝ) * ∑ i ∈ Ioo N (w + 1), ((i : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ (r : ℝ) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (w + 1)) (Nat.cast_nonneg _)
        _ ≤ 1 / 2 := by
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hNLeReal : 4 * (r : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
          rw [mul_div_assoc', div_le_div_iff₀ hN1 (by norm_num)]
          linarith
    have hProdBound : 1 / 2 ≤ ∏ p ∈ T, powerFreeLocalFactor f k p := by
      have := one_sub_sum_le_prod_one_sub T
        (fun p => (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)
        (fun p hp => (root_ratio_mem_unit_interval f k (hPrimeRange p hp).1).1)
        (fun p hp => (root_ratio_mem_unit_interval f k (hPrimeRange p hp).1).2)
      unfold powerFreeLocalFactor
      linarith
    have hNonneg : 0 ≤ partialPowerFreeProduct f k N :=
      prod_nonneg fun p hp => power_free_local_factor_nonneg f k (mem_filter.1 hp).2
    rw [hsplit]
    nlinarith
  rw [power_free_density_eq_iInf]
  refine le_ciInf fun z => ?_
  have heq : powerFreeDensityLowerBound r H k = ((4 : ℝ) ^ (k * N))⁻¹ / 2 := by
    unfold powerFreeDensityLowerBound
    rw [← hN]
    ring
  rw [heq]
  linarith [hbound z]

end ArithmeticResults.PolynomialSieveBounds
