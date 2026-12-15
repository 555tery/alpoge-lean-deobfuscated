/- Reading edition
Develops laws for properties holding at all but a bounded number of primes in a system,
covering monotonicity, conjunctions, finite intersections, existence, weighted-sum Markov
bounds and nondivisibility of a nonzero integer.
-/

import P.ExplicitBounds.P.PrimeFrameEstimateParameters

noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

def AllButFewMono : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.PrimeBlockPartition m q → m ≤ m' → (∀ P ∈ S.primeDivisors, q P → q' P) →
  S.PrimeBlockPartition m' q'

def AllButFewAnd : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.PrimeBlockPartition m q → S.PrimeBlockPartition m' q' →
  S.PrimeBlockPartition (m + m') fun P => q P ∧ q' P

def AllButFewFinsetForall : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.PrimeBlockPartition m (r i)) →
  S.PrimeBlockPartition (s.card * m) fun P => ∀ i ∈ s, r i P

def ExistsOfAllButFew : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.PrimeBlockPartition m q → m < S.primeDivisors.card → ∃ P ∈ S.primeDivisors, q P

def AllButFewZeroOfForall : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.primeDivisors, q P) → S.PrimeBlockPartition 0 q

def AllButFewOfWeightedSum : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.PrimeBlockPartition (2 * T / ε) fun P => f P ≤ ε

def AllButFewNotDvd : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.PrimeBlockPartition (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem all_but_few_mono : AllButFewMono := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm hDivides
  exact ⟨B, hB.trans hm, fun P hP hNotMem17 => hDivides P hP (hq P hP hNotMem17)⟩

theorem all_but_few_and : AllButFewAnd := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP hNotMem17 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at hNotMem17
    exact ⟨hq P hP hNotMem17.1, hq' P hP hNotMem17.2⟩

theorem all_but_few_finset_forall : AllButFewFinsetForall := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP hNotMem17 i hi =>
    hr i hi P hP fun hPi => hNotMem17 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem exists_of_all_but_few : ExistsOfAllButFew := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.primeDivisors.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, hNotMem17⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP hNotMem17⟩

theorem all_but_few_zero_of_forall : AllButFewZeroOfForall :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem card_filter_gt_le (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.half_le_log_prime P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem all_but_few_of_weighted_sum : AllButFewOfWeightedSum := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.primeDivisors.filter fun P => ε < f P,
    card_filter_gt_le S.primeDivisors f hf hε (hT S.primeDivisors),
    fun P hP hNotMem17 => not_lt.1 fun h => hNotMem17 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem all_but_few_not_dvd : AllButFewNotDvd := by
  intro A d n S u T hu hTProp
  refine ⟨S.primeDivisors.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP hNotMem17 => ?_⟩
  · have hc : (S.primeDivisors.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.card_primeFactors_le hu hTProp)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hNotMem17 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end ArithBounds
