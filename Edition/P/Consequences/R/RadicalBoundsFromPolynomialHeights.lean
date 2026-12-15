/- Reading edition
Bounds the normalized log-norm sum over primes dividing an integer by its logarithm, then
combines discriminant-dependent height bounds for separable integer polynomials into
radical lower bounds for homogenized values.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Real Module Polynomial StatementData

section
variable {F : Type} [Field F] [NumberField F]

private theorem finite_valuation_lt_one {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v hWitness => ?_
  exact ((v.valuation F).val_lt_one_iff hy).1 hWitness

private theorem finite_one_lt_valuation (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) x

private theorem finite_primes_containing_nat_cast {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | (n : 𝓞 F) ∈ v.asIdeal}.Finite := by
  refine (finite_valuation_lt_one (y := ((n : 𝓞 F) : F)) ?_).subset fun v hWitness => ?_
  · exact_mod_cast hn
  · exact (v.valuation_lt_one_iff_mem (K := F) _).2 hWitness

private theorem finsum_log_abs_norm_le_add_of_cover {P Q R : HeightOneSpectrum (𝓞 F) → Prop}
    (hQ : {v | Q v}.Finite) (hR : {v | R v}.Finite) (h : ∀ v, P v → Q v ∨ R v) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), log (Ideal.absNorm v.asIdeal)) ≤
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : Q v), log (Ideal.absNorm v.asIdeal)) +
        ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : R v), log (Ideal.absNorm v.asIdeal) := by
  classical
  have hP : {v | P v}.Finite := (hQ.union hR).subset fun v hWitness => h v hWitness
  have hl : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  change (∑ᶠ v ∈ {v | P v}, _) ≤ (∑ᶠ v ∈ {v | Q v}, _) + ∑ᶠ v ∈ {v | R v}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ,
    finsum_mem_eq_finite_toFinset_sum _ hR, ← Finset.sum_union_inter]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hl v)
    (Finset.sum_nonneg fun v _ => hl v)
  intro v hWitness
  simpa [Finset.mem_union] using h v (by simpa using hWitness)

end
private theorem integer_support_log_bound : IntegerSupportLogBound := by
  intro F _ _ n hn
  set s : Set (HeightOneSpectrum (𝓞 F)) := {v | (n : 𝓞 F) ∈ v.asIdeal}
  have hI : Ideal.span {(n : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hs : s.Finite := by
    refine (Ideal.finite_factors hI).subset fun v hWitness => ?_
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hWitness)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  change (∑ᶠ v ∈ s, log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤ log n
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, div_le_iff₀ hd]
  have hNonzero : ∀ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [← Real.log_prod hNonzero, mul_comm, ← Real.log_pow]
  have hle : Ideal.span {(n : 𝓞 F)} ≤ ∏ v ∈ hs.toFinset, v.asIdeal := by
    refine Ideal.le_of_dvd (Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) fun v hWitness => ?_)
    · have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        ((Set.Finite.mem_toFinset hs).mp hWitness))
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdvd
  have hpos : 0 < n ^ finrank ℚ F := pow_pos (Nat.pos_of_ne_zero hn) _
  have hProdPos6 : (0 : ℝ) < ∏ v ∈ hs.toFinset, (Ideal.absNorm v.asIdeal : ℝ) := by
    refine Finset.prod_pos fun v hWitness => ?_
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (hNonzero v hWitness).symm
  apply Real.log_le_log hProdPos6
  exact_mod_cast Nat.le_of_dvd hpos hdvd

private theorem cast_homogenized_eval_eq_mul_eval_div (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (homogenizedEval2 f a b : ℚ) =
      (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum,
    homogenizedEval2]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private theorem ht_rat_div_of_coprime {a b : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0) :
    ht ((a : ℚ) / b) = log (max |(a : ℝ)| |(b : ℝ)|) := by
  set x : ℚ := (a : ℚ) / b with hx
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have e : a * (x.den : ℤ) = x.num * b := by
    have h : (a : ℚ) * x.den = x.num * b := by
      rw [← Rat.mul_den_eq_num x, hx]
      field_simp
    exact_mod_cast h
  have hr : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have hA7 : a ∣ x.num := hab.dvd_of_dvd_mul_right ⟨(x.den : ℤ), by linear_combination -e⟩
  have haAux6 : x.num ∣ a := hr.dvd_of_dvd_mul_right ⟨b, by linear_combination e⟩
  have hb1 : b ∣ (x.den : ℤ) := hab.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination e⟩
  have hb2 : (x.den : ℤ) ∣ b := hr.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -e⟩
  have hnum : x.num.natAbs = a.natAbs := Int.natAbs_eq_of_dvd_dvd haAux6 hA7
  have hden : x.den = b.natAbs := by
    have := Int.natAbs_eq_of_dvd_dvd hb2 hb1
    simpa using this
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Nat.cast_max,
    hnum, hden,
    Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

private theorem valuation_int_cast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _

private theorem valuation_int_cast_lt_one_iff_mem (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) < 1 ↔ (m : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _

private theorem radical_nat_abs_mem_of_int_cast_mem {v : HeightOneSpectrum (𝓞 ℚ)} {m : ℤ} (hm : m ≠ 0)
    (h : (m : 𝓞 ℚ) ∈ v.asIdeal) :
    ((abcRadical m.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  have h1 : ((m.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl m)
    have e : ((m.natAbs : ℕ) : 𝓞 ℚ) = (m : 𝓞 ℚ) * (c : 𝓞 ℚ) := by
      rw [← Int.cast_natCast, hc, Int.cast_mul]
    rw [e]
    exact v.asIdeal.mul_mem_right _ h
  obtain ⟨k, hk⟩ := Nat.dvd_prod_primeFactors_pow_self (Int.natAbs_ne_zero.2 hm)
  have h2 : ((abcRadical m.natAbs : ℕ) : 𝓞 ℚ) ^ m.natAbs ∈ v.asIdeal := by
    rw [← Nat.cast_pow]
    unfold abcRadical
    rw [hk, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h1
  exact v.isPrime.mem_of_pow_mem _ h2

private theorem max_abs_rpow_le_radical_of_gap_principle {f : ℤ[X]} {ε A : ℝ}
    (hQ : PolynomialHeightBound2 ℚ (f.map (Int.castRingHom ℚ)) ε A)
    {a b : ℤ} (hab : IsCoprime a b) (hbF : b * homogenizedEval2 f a b ≠ 0) :
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤
      exp A * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ) := by
  set g : ℚ[X] := f.map (Int.castRingHom ℚ) with hg
  have hdeg : g.natDegree = f.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hb : b ≠ 0 := left_ne_zero_of_mul hbF
  have hF : homogenizedEval2 f a b ≠ 0 := right_ne_zero_of_mul hbF
  set x : ℚ := (a : ℚ) / b with hx
  have hRealization := cast_homogenized_eval_eq_mul_eval_div f a hb
  have hgx : aeval x g ≠ 0 := by
    rw [coe_aeval_eq_eval]
    intro h
    apply hF
    have h0 : (homogenizedEval2 f a b : ℚ) = 0 := by rw [hRealization, ← hx, ← hg, h, mul_zero]
    exact_mod_cast h0
  set N : ℕ := abcRadical (b * homogenizedEval2 f a b).natAbs with hN
  have hNBound : N ≠ 0 := (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hmem : ∀ v : HeightOneSpectrum (𝓞 ℚ), 1 < v.valuation ℚ x ∨ v.valuation ℚ (aeval x g) < 1 →
      (N : 𝓞 ℚ) ∈ v.asIdeal ∨ False := by
    intro v hWitness
    left
    refine radical_nat_abs_mem_of_int_cast_mem hbF ?_
    rw [Int.cast_mul]
    by_cases hvb : v.valuation ℚ (b : ℚ) < 1
    · exact v.asIdeal.mul_mem_right _ ((valuation_int_cast_lt_one_iff_mem v b).1 hvb)
    have hValB : v.valuation ℚ (b : ℚ) = 1 :=
      le_antisymm (valuation_int_cast_le_one v b) (not_lt.1 hvb)
    refine v.asIdeal.mul_mem_left _ ((valuation_int_cast_lt_one_iff_mem v _).1 ?_)
    rcases hWitness with hWitness | hWitness
    · rw [hx, map_div₀, hValB, div_one] at hWitness
      exact absurd (valuation_int_cast_le_one v a) (not_le.2 hWitness)
    · rw [hRealization, map_mul, map_pow, hValB, one_pow, one_mul, ← hx, ← hg, ← coe_aeval_eq_eval]
      exact hWitness
  have htc : truncCount2 g x ≤ log N := by
    have h1 := finsum_log_abs_norm_le_add_of_cover (finite_primes_containing_nat_cast (F := ℚ) hNBound)
      (by simp : {v : HeightOneSpectrum (𝓞 ℚ) | False}.Finite) hmem
    have h2 := integer_support_log_bound ℚ N hNBound
    simp only [Module.finrank_self, Nat.cast_one, div_one] at h2
    simp only [finsum_false, finsum_zero, add_zero] at h1
    rw [truncCount2, Module.finrank_self, Nat.cast_one, div_one]
    exact h1.trans h2
  have key := hQ x hgx
  rw [hdeg, hx, ht_rat_div_of_coprime hab hb, ← hx] at key
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| :=
    lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 hb)) (le_max_right _ _)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hNBound
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε)
      = exp (((f.natDegree : ℝ) - 1 - ε) * log (max |(a : ℝ)| |(b : ℝ)|)) := by
        rw [rpow_def_of_pos hH, mul_comm (log _)]
    _ ≤ exp (A + log N) := exp_le_exp.2 (by linarith)
    _ = exp A * N := by rw [exp_add, exp_log hNPos]



theorem fixed_field_bound_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) (F : Type) [Field F]
    [NumberField F] :
    FixedFieldPolynomialHeightBound F fun e H n => A e H (finrank ℚ F) n * (1 + (discr F).natAbs) := by
  intro f hf H n hH x hx
  have h₁ := h f hf H _ n hH F rfl x hx
  dsimp only at h₁
  have hL : Real.log |(discr F : ℝ)| ≤ (discr F).natAbs := by
    refine (Real.log_le_self (abs_nonneg _)).trans ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree H (finrank ℚ F) n)]

theorem rat_bound_of_linear_discr {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    FixedFieldPolynomialHeightBound ℚ fun e H n => A e H 1 n := by
  intro f hf H n hH x hx
  simpa [Rat.numberField_discr] using h f hf H 1 n hH ℚ (finrank_self ℚ) x hx

theorem homogeneous_radical_bound_of_linear {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LinearDiscriminantPolynomialBound A) :
    HomogeneousRadicalWithDenominator fun e H n => 3 ^ A e H 1 n := by
  intro f hf H n hH a b hab hbF
  refine (max_abs_rpow_le_radical_of_gap_principle (rat_bound_of_linear_discr h f hf H n hH) hab hbF).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast
  rw [← exp_one_rpow, rpow_natCast]
  exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _

end ArithmeticResults.HomogeneousMap
