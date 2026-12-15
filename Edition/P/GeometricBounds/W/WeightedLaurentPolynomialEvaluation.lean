/- Reading edition
Establishes convolution and subring bounds for Laurent coefficients, then uses weighted
degrees to compute initial polynomial evaluation coefficients and detect vanishing
relations.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.S.StandardFiltrationRing

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedLaurentEvaluation
open ArithmeticCore.MilnorWood2.Genus2 MvPolynomial HahnSeries

variable {R : Type} [CommRing R]

private theorem coeff_of_power_series_of_neg (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private def shiftedPowerSeries (k : ℕ) (x : R⸨X⸩) : PowerSeries R := PowerSeries.mk fun n : ℕ => x.coeff ((n : ℤ) - k)

private theorem eq_shifted_power_series (x : R⸨X⸩) (k : ℕ) (hx : ∀ n < -(k : ℤ), x.coeff n = 0) :
    x = single (-(k : ℤ)) 1 * ofPowerSeries ℤ R (shiftedPowerSeries k x) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + -(k : ℤ) := ⟨n + k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [coeff_of_power_series_of_neg _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, shiftedPowerSeries, PowerSeries.coeff_mk]
    congr 1

theorem shifted_mul_coeff_eq_sum {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) (w : ℕ) :
    (y * z).coeff ((w : ℤ) - (k + l : ℕ)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal w, y.coeff ((p.1 : ℤ) - k) * z.coeff ((p.2 : ℤ) - l) := by
  have h : y * z = single (-((k + l : ℕ) : ℤ)) 1 * ofPowerSeries ℤ R (shiftedPowerSeries k y * shiftedPowerSeries l z) := by
    conv_lhs => rw [eq_shifted_power_series y k hy, eq_shifted_power_series z l hz]
    have hs : single (-((k + l : ℕ) : ℤ)) (1 : R) = single (-(k : ℤ)) 1 * single (-(l : ℤ)) 1 := by
      rw [single_mul_single, mul_one, show -((k + l : ℕ) : ℤ) = -(k : ℤ) + -(l : ℤ) by push_cast; ring]
    rw [map_mul, hs, mul_mul_mul_comm]
  have hw : ((w : ℤ) - (k + l : ℕ)) = (w : ℤ) + -((k + l : ℕ) : ℤ) := by ring
  rw [h, hw, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
  simp only [shiftedPowerSeries, PowerSeries.coeff_mk]

private theorem mul_coeff_eq_zero_below_neg_add {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) : ∀ n < -((k + l : ℕ) : ℤ), (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ij.1 < -(k : ℤ)
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by push_cast at hn; omega), mul_zero]

theorem low_coeffs_in_mul (S : Subring R) {k l M : ℕ} {y z : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hZero : ∀ n < -(l : ℤ), z.coeff n = 0) (hy : LowCoeffsIn (S : Set R) k M y)
    (hz : LowCoeffsIn (S : Set R) l M z) : LowCoeffsIn (S : Set R) (k + l) M (y * z) := by
  intro w hw
  rw [shifted_mul_coeff_eq_sum hy0 hZero w]
  refine Subring.sum_mem S fun p hp => S.mul_mem ?_ ?_
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hy _ (by omega)
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hz _ (by omega)

private theorem monic_pole_one : IsMonicPole 0 (1 : R⸨X⸩) := by
  refine ⟨by simp, fun n hn => ?_⟩
  have h : n ≠ 0 := by omega
  simp [HahnSeries.coeff_one, h]

theorem is_monic_pole_pow {k : ℕ} {y : R⸨X⸩} (hy : IsMonicPole k y) (n : ℕ) : IsMonicPole (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using monic_pole_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact StandardFiltrationRing.is_monic_pole_mul5 ih hy

private theorem pow_lower_bound_and_low_coeffs (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : LowCoeffsIn (S : Set R) k M y) (n : ℕ) :
    (∀ m < -((n * k : ℕ) : ℤ), (y ^ n).coeff m = 0) ∧ LowCoeffsIn (S : Set R) (n * k) M (y ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun m hm => ?_, fun w _ => ?_⟩
    · simp only [zero_mul, Nat.cast_zero, neg_zero] at hm
      have h : m ≠ 0 := by omega
      simp [HahnSeries.coeff_one, h]
    · rw [pow_zero, HahnSeries.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ⟨mul_coeff_eq_zero_below_neg_add ih.1 hy0, low_coeffs_in_mul S ih.1 hy0 ih.2 hy⟩

theorem low_coeffs_in_pow (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : LowCoeffsIn (S : Set R) k M y) (n : ℕ) : LowCoeffsIn (S : Set R) (n * k) M (y ^ n) :=
  (pow_lower_bound_and_low_coeffs S hy0 hy n).2

theorem coeff_aeval_pair_eq_sum (y z : R⸨X⸩) (G : MvPolynomial (Fin 2) R) (n : ℤ) :
    (aeval ![y, z] G).coeff n = ∑ m ∈ G.support, G.coeff m * (y ^ m 0 * z ^ m 1).coeff n := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, algebraMap_eq_single_zero,
    HahnSeries.coeff_single_mul, sub_zero]
  simp

theorem weight_inj_on_snd_lt {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 1 < a} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (a : ℤ) ∣ ((m 1 : ℤ) - m' 1) * b := ⟨m' 0 - m 0, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab).dvd_of_dvd_mul_right hd
  have h1 : (m 1 : ℤ) - m' 1 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have hFirst : m 1 = m' 1 := by omega
  have h0 : m 0 = m' 0 := by
    have h2 : ((m 0 : ℤ) - m' 0) * a = 0 := by linear_combination hz - (b : ℤ) * h1
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact h0
  · exact hFirst

theorem weight_inj_on_fst_lt {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 0 < b} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (b : ℤ) ∣ ((m 0 : ℤ) - m' 0) * a := ⟨m' 1 - m 1, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab.symm).dvd_of_dvd_mul_right hd
  have h0 : (m 0 : ℤ) - m' 0 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have hAtZero : m 0 = m' 0 := by omega
  have h1 : m 1 = m' 1 := by
    have h2 : ((m 1 : ℤ) - m' 1) * b = 0 := by linear_combination hz - (a : ℤ) * h0
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact hAtZero
  · exact h1

private theorem monic_pole_monomial {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z) (m : Fin 2 →₀ ℕ) :
    IsMonicPole (m 0 * a + m 1 * b) (y ^ m 0 * z ^ m 1) :=
  StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow hy _) (is_monic_pole_pow hz _)

theorem aeval_coeff_at_weight_bound {a b N : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    (G : MvPolynomial (Fin 2) R) (hN : ∀ m ∈ G.support, m 0 * a + m 1 * b ≤ N) :
    (∀ n < -(N : ℤ), (aeval ![y, z] G).coeff n = 0) ∧
      (aeval ![y, z] G).coeff (-(N : ℤ)) = ∑ m ∈ G.support with m 0 * a + m 1 * b = N, G.coeff m := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [coeff_aeval_pair_eq_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := hN m hm
    rw [(monic_pole_monomial hy hz m).2 n (by omega), mul_zero]
  · rw [coeff_aeval_pair_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hN m hm
    split_ifs with h
    · rw [← h, (monic_pole_monomial hy hz m).1, mul_one]
    · rw [(monic_pole_monomial hy hz m).2 _ (by omega), mul_zero]

theorem eq_zero_of_aeval_eq_zero_of_weight_inj_on {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support)
    (h : aeval ![y, z] G = 0) : G = 0 := by
  by_contra hG
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_of_ne_empty
    (by rwa [Ne, MvPolynomial.support_eq_empty])) (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have key := (aeval_coeff_at_weight_bound hy hz G (N := G.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  rw [h, HahnSeries.coeff_zero, Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, hmax.symm⟩)] at key
  · exact (MvPolynomial.mem_support_iff.1 hm) key.symm
  · intro m' hm' hNonzero
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm ((Finset.mem_filter.1 hm').2.trans hmax)) hNonzero

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.WeightedLaurentEvaluation
