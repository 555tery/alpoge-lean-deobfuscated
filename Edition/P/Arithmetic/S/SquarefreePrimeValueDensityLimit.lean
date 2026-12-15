/- Reading edition
Combines finite sieve densities, prime distribution in arithmetic progressions and large
prime square estimates to establish a common limit for local densities and normalized
prime counts.
-/

module
public import P.Arithmetic.S.SquarefreePrimeDensityDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial Filter Topology

open scoped Classical

namespace SquarefreePrimeDensityLimit

theorem good_residue_count_le_totient (f : ℤ[X]) (l : ℕ) : goodResidueCount f l ≤ (l ^ 2).totient := by
  rw [Nat.totient, goodResidueCount]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, (ha.2.1.symm).pow_left 2⟩

theorem local_density_mem_unit_interval (f : ℤ[X]) (l : ℕ) :
    0 ≤ (goodResidueCount f l : ℝ) / (l ^ 2).totient ∧ (goodResidueCount f l : ℝ) / (l ^ 2).totient ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast good_residue_count_le_totient f l) (by positivity)⟩

theorem sieve_density_nonneg (f : ℤ[X]) (z : ℕ) : 0 ≤ sieveDensity f z := by
  unfold sieveDensity; positivity

theorem sieve_density_antitone (hS : SieveDensityProductFormula) (f : ℤ[X]) : Antitone (sieveDensity f) := by
  refine antitone_nat_of_succ_le fun z => ?_
  rw [hS f (z + 1), hS f z, Finset.range_add_one, Finset.filter_insert]
  have hP : 0 ≤ ∏ l ∈ Finset.range (z + 1) with l.Prime, (goodResidueCount f l : ℝ) / (l ^ 2).totient :=
    Finset.prod_nonneg fun l _ => (local_density_mem_unit_interval f l).1
  split_ifs with hz
  · rw [Finset.prod_insert (by simp)]
    exact mul_le_of_le_one_left hP (local_density_mem_unit_interval f (z + 1)).2
  · exact le_rfl

theorem prime_coprime_sieve_modulus {p z : ℕ} (hp : p.Prime) (hz : z < p) : p.Coprime (sieveModulus z) := by
  unfold sieveModulus primorial
  refine Nat.Coprime.pow_right 2 (Nat.Coprime.prod_right fun q hq => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  exact (Nat.coprime_primes hp hq.2).2 (by omega)

theorem prime_sq_dvd_sieve_modulus {l z : ℕ} (hl : l.Prime) (hz : l ≤ z) : (l : ℤ) ^ 2 ∣ (sieveModulus z : ℤ) := by
  have h : l ∣ primorial z :=
    Finset.dvd_prod_of_mem _ (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hl⟩)
  unfold sieveModulus
  exact_mod_cast pow_dvd_pow_of_dvd h 2

theorem dvd_eval_iff_dvd_eval_mod2 (f : ℤ[X]) {d : ℤ} {Q : ℕ} (hd : d ∣ (Q : ℤ)) (p : ℕ) :
    d ∣ f.eval ((p : ℕ) : ℤ) ↔ d ∣ f.eval (((p % Q : ℕ)) : ℤ) := by
  have hQ : (Q : ℤ) ∣ (p : ℤ) - ((p % Q : ℕ) : ℤ) := by
    refine ⟨(p / Q : ℕ), ?_⟩
    have := Nat.mod_add_div p Q
    have : ((p % Q : ℕ) : ℤ) + (Q : ℤ) * ((p / Q : ℕ) : ℤ) = p := by exact_mod_cast this
    linarith
  have h1 : d ∣ f.eval ((p : ℕ) : ℤ) - f.eval (((p % Q : ℕ)) : ℤ) :=
    (hd.trans hQ).trans (sub_dvd_eval_sub _ _ _)
  constructor
  · intro h
    have := dvd_sub h h1
    rwa [sub_sub_cancel] at this
  · intro h
    have := dvd_add h h1
    rwa [add_sub_cancel] at this

theorem prime_sq_not_dvd_of_squarefree {n : ℤ} (hn : Squarefree n) {l : ℕ} (hl : l.Prime) : ¬ (l : ℤ) ^ 2 ∣ n := by
  intro h
  have h' : l * l ∣ n.natAbs := by
    rw [← Int.natCast_dvd]; push_cast; rwa [← pow_two]
  exact (Nat.squarefree_iff_prime_squarefree.1 (Int.squarefree_natAbs.2 hn)) l hl h'

theorem exists_prime_sq_dvd_of_not_squarefree {n : ℤ} (hn : ¬ Squarefree n) : ∃ l : ℕ, l.Prime ∧ (l : ℤ) ^ 2 ∣ n := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨l, hl, h⟩ := hn
  refine ⟨l, hl, ?_⟩
  rw [pow_two]
  exact_mod_cast Int.natCast_dvd.2 h

theorem prime_mod_mem_good_residues (f : ℤ[X]) {p z : ℕ} (hp : p.Prime) (hz : z < p)
    (hsq : Squarefree (f.eval ((p : ℕ) : ℤ))) : p % sieveModulus z ∈ admissibleResidues f z := by
  have hQ : 0 < sieveModulus z := pow_pos (primorial_pos z) 2
  have hc := prime_coprime_sieve_modulus hp hz
  simp only [admissibleResidues, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ hQ, ?_, fun l hl hLogHeight2 => ?_⟩
  · show Nat.gcd (p % sieveModulus z) (sieveModulus z) = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  · rw [← dvd_eval_iff_dvd_eval_mod2 f (prime_sq_dvd_sieve_modulus hLogHeight2 (by omega)) p]
    exact prime_sq_not_dvd_of_squarefree hsq hLogHeight2

theorem count_le_admissible_primes_add (f : ℤ[X]) (z X : ℕ) :
    squarefreePrimeValueCount f X ≤
      {p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card + (z + 1) := by
  unfold squarefreePrimeValueCount
  calc _ ≤ ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z} ∪
          Finset.range (z + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hp ⊢
        by_cases hz : p < z + 1
        · exact Or.inr hz
        · exact Or.inl ⟨hp.1, hp.2.1, prime_mod_mem_good_residues f hp.2.1 (by omega) hp.2.2⟩
    _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_range]

theorem card_zeros_le_card_roots (f : ℤ[X]) (hf : f ≠ 0) (X : ℕ) :
    {p ∈ Finset.range (X + 1) | f.eval ((p : ℕ) : ℤ) = 0}.card ≤ f.roots.toFinset.card := by
  refine Finset.card_le_card_of_injOn (fun p : ℕ => (p : ℤ)) (fun p hp => ?_) (fun a _ b _ h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    exact hp.2
  · exact Nat.cast_injective h

theorem sieved_prime_count_le_with_errors (f : ℤ[X]) (z X : ℕ) :
    {p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card ≤
      squarefreePrimeValueCount f X + {p ∈ Finset.range (X + 1) | f.eval ((p : ℕ) : ℤ) = 0}.card +
        {p ∈ Finset.range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
          ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)}.card := by
  unfold squarefreePrimeValueCount
  refine (Finset.card_le_card ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hp ⊢
  obtain ⟨hX, hp, hadm⟩ := hp
  by_cases hsq : Squarefree (f.eval ((p : ℕ) : ℤ))
  · exact Or.inl (Or.inl ⟨hX, hp, hsq⟩)
  by_cases h0 : f.eval ((p : ℕ) : ℤ) = 0
  · exact Or.inl (Or.inr ⟨hX, h0⟩)
  obtain ⟨l, hl, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree hsq
  refine Or.inr ⟨hX, hp, h0, l, hl, ?_, hdvd⟩
  by_contra hLogNonneg2
  push Not at hLogNonneg2
  simp only [admissibleResidues, Finset.mem_filter, Finset.mem_range] at hadm
  exact hadm.2.2 l (by omega) hl ((dvd_eval_iff_dvd_eval_mod2 f (prime_sq_dvd_sieve_modulus hl hLogNonneg2) p).1 hdvd)

theorem card_mul_log_le_sum_log_add (s : Finset ℕ) {X : ℕ} (hX : 1 ≤ X) :
    (s.card : ℝ) * Real.log X ≤ (Real.sqrt X + 1) * Real.log X + 2 * ∑ p ∈ s, Real.log p := by
  have hLogXLe : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun p : ℕ => p * p ≤ X)]
  have h1 : (({p ∈ s | p * p ≤ X}.card : ℕ) : ℝ) ≤ Real.sqrt X + 1 := by
    have : {p ∈ s | p * p ≤ X}.card ≤ Nat.sqrt X + 1 := by
      refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_range _).le
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact Nat.lt_succ_of_le (Nat.le_sqrt.2 hp.2)
    have h2 : ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt X := Real.nat_sqrt_le_real_sqrt
    calc ((({p ∈ s | p * p ≤ X}.card : ℕ)) : ℝ) ≤ ((Nat.sqrt X + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := by push_cast; linarith
  have h3 : ((({p ∈ s | ¬ p * p ≤ X}.card : ℕ)) : ℝ) * Real.log X ≤ 2 * ∑ p ∈ s, Real.log p := by
    calc ((({p ∈ s | ¬ p * p ≤ X}.card : ℕ)) : ℝ) * Real.log X = ∑ p ∈ s with ¬ p * p ≤ X, Real.log X := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ s with ¬ p * p ≤ X, 2 * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          have hp0 : 0 < p := by
            rcases Nat.eq_zero_or_pos p with h | h
            · subst h; omega
            · exact h
          have : (X : ℝ) ≤ (p : ℝ) * p := by exact_mod_cast (by omega : X ≤ p * p)
          have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
          calc Real.log X ≤ Real.log ((p : ℝ) * p) := Real.log_le_log (by exact_mod_cast hX) this
            _ = 2 * Real.log p := by rw [Real.log_mul hpr.ne' hpr.ne']; ring
      _ = 2 * ∑ p ∈ s with ¬ p * p ≤ X, Real.log p := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ p ∈ s, Real.log p := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun p : ℕ => ¬ p * p ≤ X) s) fun p _ _ => Real.log_natCast_nonneg p)
            (by norm_num)
  push_cast
  nlinarith

theorem tendsto_log_div_natCast_zero : Tendsto (fun X : ℕ => Real.log X / X) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

theorem tendsto_sqrt_add_one_log_div_zero : Tendsto (fun X : ℕ => (Real.sqrt X + 1) * Real.log X / X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := (h1.add h2).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hx
  have hsq : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hx.le).symm
  simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]
  rw [add_mul, one_mul, add_div]
  congr 1
  rw [div_eq_div_iff hs.ne' hx.ne']
  linear_combination Real.log X * hsq

theorem tendsto_rpow_one_sub_div_zero {θ : ℝ} (hθ : 0 < θ) : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ) / X) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hx : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  simp only [Function.comp_apply]
  rw [← Real.rpow_sub_one hx]
  congr 1
  ring

end SquarefreePrimeDensityLimit

open SquarefreePrimeDensityLimit in
theorem squarefree_prime_density_limit (hS : SieveDensityProductFormula) (hA : SievedPrimeDensityLimit) (hB :
    LargePrimeSquareLogSumBound) :
    SquarefreePrimeDensityLimit := by
  intro hP f η hsep hdeg hη hEightEq hBadCard
  obtain ⟨z₀, K, hK⟩ := hB f η hsep hdeg hη hEightEq hBadCard
  have hfNeZero2 : f ≠ 0 := by rintro rfl; simp at hdeg
  have hbdd : BddBelow (Set.range (sieveDensity f)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact sieve_density_nonneg f z⟩
  have hc := tendsto_atTop_ciInf (sieve_density_antitone hS f) hbdd
  refine ⟨_, hc, ?_⟩
  set c := ⨅ z, sieveDensity f z
  have hlog : ∀ X : ℕ, 0 ≤ Real.log X / X := fun X =>
    div_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg X)
  have hInd2 : ∀ z X : ℕ, (squarefreePrimeValueCount f X : ℝ) * Real.log X / X ≤
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) * Real.log X / X +
        ((z : ℝ) + 1) * (Real.log X / X) := by
    intro z X
    have h : (squarefreePrimeValueCount f X : ℝ) ≤
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) + ((z : ℝ) + 1) := by
      exact_mod_cast count_le_admissible_primes_add f z X
    rw [mul_div_assoc, mul_div_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right h (hlog X)
  have hLow4 : ∀ z : ℕ, z₀ ≤ z → ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) * Real.log X / X -
          (f.roots.toFinset.card : ℝ) * (Real.log X / X) - (Real.sqrt X + 1) * Real.log X / X -
          2 * C * ((X : ℝ) ^ (1 - η / 2) / X) - 2 * (K * Real.log z / z) ≤
        (squarefreePrimeValueCount f X : ℝ) * Real.log X / X := by
    intro z hz
    obtain ⟨C, hC⟩ := hK z hz
    refine ⟨C, fun X hX => ?_⟩
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hL := Real.log_natCast_nonneg X
    have hCount : ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) ≤
        (squarefreePrimeValueCount f X : ℝ) + (f.roots.toFinset.card : ℝ) +
          ({p ∈ Finset.range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
            ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)}.card : ℝ) := by
      have h4 := Nat.cast_le (α := ℝ) |>.2 ((sieved_prime_count_le_with_errors f z X).trans
        (Nat.add_le_add_right (Nat.add_le_add_left (card_zeros_le_card_roots f hfNeZero2 X) _) _))
      rw [Nat.cast_add, Nat.cast_add] at h4
      exact h4
    have hPrimeCount := (card_mul_log_le_sum_log_add {p ∈ Finset.range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
      ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)} hX).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC X) (by norm_num : (0 : ℝ) ≤ 2)))
    have hk : K * (X : ℝ) * Real.log z / z = K * Real.log z / z * X := by ring
    rw [hk] at hPrimeCount
    have key := mul_le_mul_of_nonneg_right hCount hL
    have e : ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) *
          Real.log X / X - (f.roots.toFinset.card : ℝ) * (Real.log X / X) -
          (Real.sqrt X + 1) * Real.log X / X - 2 * C * ((X : ℝ) ^ (1 - η / 2) / X) - 2 * (K * Real.log z / z) =
        (({p ∈ Finset.range (X + 1) | p.Prime ∧ p % sieveModulus z ∈ admissibleResidues f z}.card : ℝ) * Real.log X -
          (f.roots.toFinset.card : ℝ) * Real.log X - (Real.sqrt X + 1) * Real.log X -
          2 * C * (X : ℝ) ^ (1 - η / 2) - 2 * (K * Real.log z / z) * X) / X := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hx]
    nlinarith
  have hkz : Tendsto (fun z : ℕ => 2 * (K * Real.log z / z)) atTop (𝓝 0) := by
    have := (tendsto_log_div_natCast_zero.const_mul K).const_mul 2
    simp only [mul_zero] at this
    refine this.congr fun z => ?_
    ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hz, hSizeBound18⟩ :=
      ((eventually_ge_atTop z₀).and ((tendsto_order.1 hkz).2 ((c - a) / 2) (by linarith))).exists
    obtain ⟨C, hC⟩ := hLow4 z hz
    have hcz : c ≤ sieveDensity f z := ciInf_le hbdd z
    have hLinearAux2 := (((((hA hP f z).sub (tendsto_log_div_natCast_zero.const_mul (f.roots.toFinset.card : ℝ))).sub
      tendsto_sqrt_add_one_log_div_zero).sub ((tendsto_rpow_one_sub_div_zero (by linarith : 0 < η / 2)).const_mul (2 * C))).sub
        (tendsto_const_nhds (x := 2 * (K * Real.log z / z))))
    simp only [mul_zero, sub_zero] at hLinearAux2
    filter_upwards [(tendsto_order.1 hLinearAux2).1 a (by linarith), eventually_ge_atTop 1] with X h1 h2
    exact lt_of_lt_of_le h1 (hC X h2)
  · obtain ⟨z, hz⟩ := ((tendsto_order.1 hc).2 b hb).exists
    have hU := (hA hP f z).add (tendsto_log_div_natCast_zero.const_mul ((z : ℝ) + 1))
    rw [mul_zero, add_zero] at hU
    filter_upwards [(tendsto_order.1 hU).2 b hz] with X h
    exact lt_of_le_of_lt (hInd2 z X) h

end ArithmeticCore.PolynomialValues2
