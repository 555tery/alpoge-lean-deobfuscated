/- Reading edition
Derives coefficient bounds for a monic pair relation by clearing Laurent poles and
distinguishing monomials through their coprime weighted degrees.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.W.WeightedNormBoundsForSeriesRelations
import P.GeometricBounds.N.NonarchimedeanCoeffBounds

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2 HahnSeries
open WeightedNormEstimates Auxiliary30


private theorem eq_single_mul_of_power_series_of_coeff_zero3 {E : Type} [Field E] (x : E⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ E (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem exponents_eq_of_weight_eq {a b : ℕ} (hab : a.Coprime b) {m m' : Fin 2 →₀ ℕ} (hm1 : m 1 < a) (hOneLeM : m' 1 < a)
    (ha : 0 < a) (heq : m 0 * a + m 1 * b = m' 0 * a + m' 1 * b) : m = m' := by
  have hCongr3 : m 1 * b ≡ m' 1 * b [MOD a] := by
    have h1 := congrArg (· % a) heq
    simp only [Nat.add_comm (m 0 * a), Nat.add_comm (m' 0 * a), Nat.add_mul_mod_self_right] at h1
    exact h1
  have h1 : m 1 = m' 1 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hab hCongr3) hm1 hOneLeM
  have h0 : m 0 = m' 0 := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_right ha (by omega)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem single_one_pow_mul_single_neg_eq_one {E : Type} [Field E] (a : ℕ) :
    (single (1 : ℤ) (1 : E)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem pair_relation_after_clearing_poles {E : Type} [Field E] {a b : ℕ} {y z : E⸨X⸩} {F : MvPolynomial (Fin 2) E}
    {Y Z : PowerSeries E} (hMemFilter : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ E Y)
    (hPointSupport : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ E Z) (hF : IsMonicPairRelation a b y z F) :
    Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1 = 0 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : E) with hs
  have hY : ofPowerSeries ℤ E Y = s ^ a * y := by
    rw [hMemFilter, ← mul_assoc, single_one_pow_mul_single_neg_eq_one, one_mul]
  have hDataZ : ofPowerSeries ℤ E Z = s ^ b * z := by
    rw [hPointSupport, ← mul_assoc, single_one_pow_mul_single_neg_eq_one, one_mul]
  have hX : ofPowerSeries ℤ E PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have hAeval : z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) = 0 := by
    have h0 := hF.1
    rw [hFH, map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h0
    simpa [Fin.prod_univ_two] using h0
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, map_add, map_sub, map_sum, map_pow, map_pow, hY, hDataZ]
  have hPointwise : ∀ m ∈ H.support, ofPowerSeries ℤ E (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF.2 m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, hDataZ, ofPowerSeries_C, algebraMap_eq_single_zero,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl hPointwise, ← Finset.mul_sum]
  calc (s ^ b * z) ^ a - (s ^ a * y) ^ b + s ^ (a * b) * ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)
      = s ^ (a * b) * (z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
        ring
    _ = 0 := by rw [hAeval, mul_zero]


theorem pair_relation_coeff_bounds : PairRelationCoeffBounds := by
  intro E _ _ v a b y z F B ha hb hab hy hz hF hB hyMem hNotMem w
  have hMemFilter := eq_single_mul_of_power_series_of_coeff_zero3 y (-(a : ℤ)) hy.2
  have hPointSupport := eq_single_mul_of_power_series_of_coeff_zero3 z (-(b : ℤ)) hz.2
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hYDef
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with hZDef
  have hrel := pair_relation_after_clearing_poles hMemFilter hPointSupport hF
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  have hCoeffY : ∀ k : ℕ, PowerSeries.coeff k Y = y.coeff ((k : ℤ) - a) := by
    intro k
    rw [hYDef, PowerSeries.coeff_mk, sub_eq_add_neg]
  have hCoeffZ : ∀ k : ℕ, PowerSeries.coeff k Z = z.coeff ((k : ℤ) - b) := by
    intro k
    rw [hZDef, PowerSeries.coeff_mk, sub_eq_add_neg]
  have hYNonneg : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCoeffY]
    simpa using hy.1
  have hZPos : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCoeffZ]
    simpa using hz.1
  have hbounds : ∀ m ∈ H.support, m 0 < b ∧ m 1 < a := by
    intro m hm
    have hlt := hF.2 m hm
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> simp only [not_lt] at hc <;> nlinarith
  have hw : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) ∧ a * b - (m 0 * a + m 1 * b) ≤ a * b := by
    intro m hm
    have hlt := hF.2 m hm
    omega
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => a * b - (m 0 * a + m 1 * b)) H.support := by
    intro m hm m' hm' heq
    have hlt := hF.2 m hm
    have hlt' := hF.2 m' hm'
    exact exponents_eq_of_weight_eq hab (hbounds m hm).2 (hbounds m' hm').2 ha (by simp only at heq; omega)
  have he : ∀ m ∈ H.support, m 0 ≤ b := fun m hm => (hbounds m hm).1.le
  have hf : ∀ m ∈ H.support, m 1 ≤ a := fun m hm => (hbounds m hm).2.le
  have hYBound3 : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k := fun k => by rw [hCoeffY]; exact hyMem k
  have hZBound8 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k := fun k hk => by rw [hCoeffZ]; exact hNotMem k hk
  refine ⟨fun hva => ?_, fun hWitness => ?_⟩
  · have hExp : 4 * a + 2 * b + 6 ≤ 2 ^ (a * b + 5) := by
      obtain ⟨n, hn⟩ : ∃ n, n = a * b := ⟨_, rfl⟩
      have han : a ≤ n := hn ▸ Nat.le_mul_of_pos_right a hb
      have hOneLe12 : b ≤ n := hn ▸ Nat.le_mul_of_pos_left b ha
      have htwo : n < 2 ^ n := Nat.lt_two_pow_self
      rw [← hn, _root_.pow_add]
      norm_num
      omega
    rw [← hCoeffZ]
    calc v (PowerSeries.coeff w Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ w :=
          series_coeff_bound_of_abs_exp_ge_one v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
            (fun m => m 1) a b Y Z B hYNonneg hZPos hrel hw hinj he hf hB hYBound3 hZBound8 hva w
      _ ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w := by
          gcongr
          · norm_num
  · rw [← hCoeffZ]
    exact nonarchimedean_series_coeff_bound v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
      (fun m => m 1) a b Y Z B hYNonneg hZPos hrel hw hinj hB hYBound3 hZBound8 hWitness (Nat.cast_ne_zero.mpr ha.ne') w

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
