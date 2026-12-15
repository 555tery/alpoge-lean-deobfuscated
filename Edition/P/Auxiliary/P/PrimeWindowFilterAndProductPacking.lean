/- Reading edition
Develops the density-one filter on prime windows around J¹⁰, proving Markov and
divisibility exclusion bounds, countable diagonalization, and packing of pairwise disjoint
prime subsets with prescribed logarithmic product densities.
-/

module

public import P.Auxiliary.L.LocalLawsAndBoxCouplings
import P.Auxiliary.U.UltrafilterLimitsAndDiagonalSelection
import P.PrimeCoordinates.D.DyadicPrimeCountingLowerBound
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
variable (R : GrowthScale)

theorem eventually_primeWindow_card_ge : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.joinShiftedUnit i).card := by
  filter_upwards [R.hIndexJ.eventually_ge_atTop (361 ^ 2)] with i hi
  have hIndexJ : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ hIndexJ
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes ⌊R.J i ^ 10⌋₊ ⊆ R.joinShiftedUnit i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.joinShiftedUnit i).card :=
    (PrimeCoordinates.InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes hi (by linarith)).trans (Nat.cast_le.2
        (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) hIndexJ]

private theorem eventually_J_ge_one_and_card_ge : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.joinShiftedUnit i).card :=
  (tendsto_scale_atTop.eventually_ge_atTop 1).and (R.eventually_primeWindow_card_ge.filter_mono R.hU)

private theorem eventually_primeWindow_card_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.joinShiftedUnit i).card := by
  filter_upwards [R.eventually_J_ge_one_and_card_ge] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem prime_of_mem_primeWindow {i P : ℕ} (h : P ∈ R.joinShiftedUnit i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem mem_primeFilter_iff {A : Set (ℕ × ℕ)} : A ∈ R.primeDensityFilter ↔
    Tendsto (R.exists_rounded_average A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def badPrimes (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.joinShiftedUnit i).filter fun P => (i, P) ∉ A

private theorem mem_badPrimes_iff {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.badPrimes A i ↔ P ∈ R.joinShiftedUnit i ∧ (i, P) ∉ A := by
  simp [badPrimes]

private theorem badDensity_eq_card_div (A : Set (ℕ × ℕ)) (i : ℕ) : R.exists_rounded_average A i =
    ((R.badPrimes A i).card : ℝ) / (R.joinShiftedUnit i).card := by
  rw [exists_rounded_average, ← Set.ncard_coe_finset (R.badPrimes A i)]
  simp only [← R.mem_badPrimes_iff, Finset.setOfPred_mem]

private theorem badDensity_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.exists_rounded_average A i := by
  unfold exists_rounded_average
  positivity

private theorem mem_primeFilter_of_eventually_forall {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ P ∈ R.joinShiftedUnit i, (i, P) ∈ A) :
    A ∈ R.primeDensityFilter := by
  refine R.mem_primeFilter_iff.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hBadPrimesEq : R.badPrimes A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.mem_badPrimes_iff.1 hP).2 (hi P (R.mem_badPrimes_iff.1 hP).1)
  simp [badDensity_eq_card_div, hBadPrimesEq]

instance : R.primeDensityFilter.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.exists_rounded_average ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_primeFilter_iff.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.exists_rounded_average ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.eventually_primeWindow_card_pos.mono fun i hi => ?_)
    have hBadPrimesEq : R.badPrimes ∅ i = R.joinShiftedUnit i := Finset.ext fun P => by simp [mem_badPrimes_iff]
    rw [badDensity_eq_card_div, hBadPrimesEq, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.indexedPrimeFilter.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.primeDensityFilter :=
    R.mem_primeFilter_of_eventually_forall (Eventually.of_forall fun _ _ hP => R.prime_of_mem_primeWindow hP)
  obtain ⟨p, hPMemA, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hPMemA⟩

theorem tendsto_fst_primeFilter : Tendsto Prod.fst R.primeDensityFilter (R.U : Filter ℕ) := fun _ hS =>
  R.mem_primeFilter_of_eventually_forall (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_fst_primesFilter : Tendsto Prod.fst R.indexedPrimeFilter (R.U : Filter ℕ) := R.tendsto_fst_primeFilter.comp tendsto_comap

theorem eventually_mem_primeWindow : ∀ᶠ p in R.primeDensityFilter, p.2 ∈ R.joinShiftedUnit p.1 :=
    R.mem_primeFilter_of_eventually_forall (Eventually.of_forall fun _ _ hP => hP)

theorem mem_coefficient_window_iff {i P : ℕ} (h : P ∈ R.joinShiftedUnit i) (hIndexJ : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hPCastLe : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.prime_of_mem_primeWindow h, Nat.ceil_le.1 h1, hPCastLe, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hPCastLe.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem eventually_primesFilter_iff {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.indexedPrimeFilter, q p) ↔ ∀ᶠ p in R.primeDensityFilter, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [indexedPrimeFilter, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem eventually_not_mem_of_card_le_mul (badLocus : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((badLocus i).card : ℝ) ≤ δ i * (R.joinShiftedUnit i).card) :
    ∀ᶠ p in R.primeDensityFilter, p.2 ∉ badLocus p.1 := by
  refine R.mem_primeFilter_iff.2 (squeeze_zero' (Eventually.of_forall (R.badDensity_nonneg _)) ?_ hδ)
  filter_upwards [h, R.eventually_primeWindow_card_pos] with i hi hpos
  rw [badDensity_eq_card_div, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_badPrimes_iff.1 hP).2

private theorem eventually_not_mem_of_card_le_pow (badLocus : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((badLocus i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.primeDensityFilter, p.2 ∉ badLocus p.1 := by
  refine R.eventually_not_mem_of_card_le_mul badLocus (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendsto_scale_atTop) ?_
  filter_upwards [h, R.eventually_J_ge_one_and_card_ge] with i hi hJoinShiftedUnit
  have hIndexJ : 0 < R.J i := zero_lt_one.trans_le hJoinShiftedUnit.1
  calc ((badLocus i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.joinShiftedUnit i).card := mul_le_mul_of_nonneg_left hJoinShiftedUnit.2 (by positivity)

theorem exists_diagonal_goodPrimes (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.primeDensityFilter) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.primeDensityFilter := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, hMSpec⟩ := exists_nat_cutoff_of_le_atTop R.U R.hU (fun n i => R.exists_rounded_average (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.mem_primeFilter_iff.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.joinShiftedUnit i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.mem_primeFilter_iff.2 (squeeze_zero' (Eventually.of_forall (R.badDensity_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [hMSpec] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [badDensity_eq_card_div, badDensity_eq_card_div]
    congr 3
    ext P
    simp +contextual [mem_badPrimes_iff]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem eventually_le_inv_sq_of_sum_log (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.joinShiftedUnit i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeDensityFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have hEventuallyNotMem := R.eventually_not_mem_of_card_le_pow (fun i => (R.joinShiftedUnit i).filter fun P =>
      1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.eventually_J_ge_one_and_card_ge] with i hi hJoinShiftedUnit
    have hIndexJ : 0 < R.J i := zero_lt_one.trans_le hJoinShiftedUnit.1
    refine (PrimeBlockPartition.card_large_weights_le _ (fun _ => R.prime_of_mem_primeWindow) _ (fun P _ =>
        h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [hJoinShiftedUnit.1, by norm_num])
  filter_upwards [hEventuallyNotMem, R.eventually_mem_primeWindow] with p hp hJoinShiftedUnit
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hJoinShiftedUnit, hlt⟩)

theorem eventually_not_dvd_of_exp_bound (u : IntegerSequence) (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDensityFilter, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have hEventuallyNotMem := R.eventually_not_mem_of_card_le_pow (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.eventually_J_ge_one_and_card_ge] with i hi hNonzero hJoinShiftedUnit
    refine (PrimeBlockPartition.card_primeFactors_le hNonzero hi).trans ?_
    have hIndexJ : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hJoinShiftedUnit.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) hIndexJ (zero_le_one.trans hJoinShiftedUnit.1) (abs_nonneg C)])
  filter_upwards [hEventuallyNotMem, R.eventually_mem_primeWindow,
      R.tendsto_fst_primeFilter.eventually h0] with p hp hJoinShiftedUnit hNonzero hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.prime_of_mem_primeWindow hJoinShiftedUnit, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hNonzero⟩)

theorem eventually_primes_le_inv_sq (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.indexedPrimeFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.joinShiftedUnit i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i hInvNonneg4 hi
    refine le_trans (le_of_eq ?_) (hi ((R.joinShiftedUnit i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.prime_of_mem_primeWindow]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (hInvNonneg4 P)]
  refine R.eventually_primesFilter_iff.2 ((R.eventually_le_inv_sq_of_sum_log g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem eventually_primes_not_dvd (u : IntegerSequence) (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.eventually_primesFilter_iff.2 ((R.eventually_not_dvd_of_exp_bound u hu h0).mono fun _ hp _ => hp)

private theorem eventually_card_ge_of_mem_primeFilter (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.primeDensityFilter) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.mem_primeFilter_iff.1 hS).eventually_le_const one_half_pos, R.eventually_primeWindow_card_pos,
      R.eventually_J_ge_one_and_card_ge]
    with i hi hpos hJoinShiftedUnit
  rw [badDensity_eq_card_div, div_le_iff₀ hpos] at hi
  set T := R.badPrimes {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.joinShiftedUnit i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.mem_badPrimes_iff.2 ⟨hP, hn⟩)
  have hcard : ((R.joinShiftedUnit i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hJoinShiftedUnit.2]

private theorem tendsto_log_prime_bound_div_J : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hLogBound28 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_scale_atTop
  refine Tendsto.congr' ?_ (by simpa using hconst.add (hLogBound28.const_mul 10))
  filter_upwards [tendsto_scale_atTop.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem eventually_mul_linear_le_pow (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1, tendsto_scale_atTop.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem exists_disjoint_prime_products (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) (hm : {p :
    ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter)
    (N : ℕ → ℕ) (hN : R.ExpBounded (constantLift N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.primeDensityFilter := by
    filter_upwards [hm, R.eventually_not_dvd_of_exp_bound (constantLift N) hN (Eventually.of_forall
        fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have hExistsBlocks : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hJoinShiftedUnit : ∀ P ∈ S i, P ∈ R.joinShiftedUnit i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have hLogBound28 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.prime_of_mem_primeWindow (hJoinShiftedUnit P hP)).pos)
            (R.mem_coefficient_window_iff (hJoinShiftedUnit P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, hBlockBounds⟩ := PrimeBlockPartition.exists_disjoint_prime_blocks (S i) (fun P hP =>
          R.prime_of_mem_primeWindow (hJoinShiftedUnit P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL hLogBound28 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => hBlockBounds⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj hBlockBounds using hExistsBlocks
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have hEventuallyLogBounds : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.eventually_J_ge_one_and_card_ge, R.eventually_mul_linear_le_pow m w,
        R.eventually_card_ge_of_mem_primeFilter S hS] with i hIndexJ hDoubleExpBound hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le hIndexJ.1
    obtain ⟨h1, h2⟩ := hBlockBounds i hIndexJ.1 (hDoubleExpBound.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendsto_log_prime_bound_div_J.const_sub w)
    tendsto_const_nhds (hEventuallyLogBounds.mono fun _ h => h.1) (hEventuallyLogBounds.mono fun _ h => h.2)

end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
