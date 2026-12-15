/- Reading edition
Bounds the number of prime embedding pairs by logarithmic prime weight sums using p‑adic
valuations and integer log heights, then derives that the good primes predicate forms a
monotone filter.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def homFiberAtPrime (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* ResidueClosureWittVectors P) :=
  B.preimage (fun τ : 𝓞 F →+* ResidueClosureWittVectors P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem mem_hom_fiber_at_prime {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* ResidueClosureWittVectors P} :
    τ ∈ homFiberAtPrime B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem card_hom_fiber_at_prime (B : Finset (Pair F)) (P : Nat.Primes) :
    (homFiberAtPrime B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem card_half_le_prime_log_sum (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((homFiberAtPrime B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← card_hom_fiber_at_prime]
  have hLogBound28 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.half_le_log_prime P.2
  calc ((homFiberAtPrime B P).card : ℝ) * (1 / 2) ≤ (homFiberAtPrime B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left hLogBound28 (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem int_height_eq_log_nat_abs {m : ℤ} (hm : m ≠ 0) : ArithmeticCore.integerLogHeight m = Real.log (m.natAbs : ℝ) := by
  rw [ArithmeticCore.integerLogHeight, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem logHeight_pow2 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : ArithmeticCore.integerLogHeight (m ^ G) = G * ArithmeticCore.integerLogHeight m := by
  rw [int_height_eq_log_nat_abs (pow_ne_zero G hm), int_height_eq_log_nat_abs hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padic_val_int_pow (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

private def primesEmbedding : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

private theorem sum_padicVal_log_le_logHeight {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ ArithmeticCore.integerLogHeight m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [int_height_eq_log_nat_abs hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primesEmbedding, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primesEmbedding).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem logNorm_bounds_padic_weights (a : 𝓞 F) (ha : a ≠ 0) :
    logWeightedSumBound (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (logNorm2 a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (sum_padicVal_log_le_logHeight hN s) (Nat.cast_nonneg _)
    _ = logNorm2 a := rfl

end Count

section Window
variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n)

private theorem dim_pos3 (A : LocalExpansionData) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim2

private theorem card_le_of_log_bound (B : Finset A.pairConsistencyIndicator) (w : Nat.Primes → ℝ) {X : ℝ} (hX : logWeightedSumBound w X)
    (hw : ∀ P, ((homFiberAtPrime B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := card_half_le_prime_log_sum B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dim_pos3 A).le]

private theorem forMostGoodPrimes_mono {m m' : ℝ} {q q' : A.pairConsistencyIndicator → Prop} (h : S.ForMostGoodPrimes m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.ForMostGoodPrimes m' q' := by
  obtain ⟨B, hB, hBBound⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dim_pos3 A).le),
    fun P hP hPNotMem2 => hq P hP (hBBound P hP hPNotMem2)⟩

private theorem forMostGoodPrimes_of_reduction {f : A.pairConsistencyIndicator → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.ImportedBelow f g)
    (hg : logWeightedSumBound g X) (hε : 0 < ε) : S.ForMostGoodPrimes (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP hPNotMem2 => not_lt.1 fun h => hPNotMem2 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : logWeightedSumBound (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((homFiberAtPrime (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (homFiberAtPrime (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ homFiberAtPrime (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (mem_hom_fiber_at_prime.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (card_le_of_log_bound _ _ hX hw).trans_eq (by ring)

private theorem forMostGoodPrimes_of_weight (pc : WittHomCountBounds) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : logWeightedSumBound g X)
    (hε : 0 < ε) :
    S.ForMostGoodPrimes (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine forMostGoodPrimes_of_reduction S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ tau3 ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold LocalExpansionData.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

theorem good_primes_filter_holds : ModelBoundsFromWittCounts := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => forMostGoodPrimes_mono S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      exists_of_lt_card := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      bound_of_rel := fun hf hg hε => forMostGoodPrimes_of_reduction S hf hg hε
      of_prime := fun hg hε => forMostGoodPrimes_of_weight S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP hPNotMem2 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at hPNotMem2
      exact ⟨hq P hP hPNotMem2.1, hq' P hP hPNotMem2.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.pairConsistencyIndicator, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP hPNotMem2 i hi =>
      hr i hi P hP fun hPi => hPNotMem2 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold IntervalDimensionModel.card at h1
      rwa [lt_div_iff₀ (dim_pos3 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPNotMem, hPNotMem2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPNotMem, hq P hPNotMem hPNotMem2⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP hPNotMem2 => not_not.1 fun h => hPNotMem2 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((homFiberAtPrime (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((homFiberAtPrime (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (mem_hom_fiber_at_prime.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dim_pos3 A).ne'
      unfold LocalExpansionData.dim
      field_simp
    have hL := logNorm_bounds_padic_weights u hu
    exact card_le_of_log_bound _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := card_hom_fiber_at_prime (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold LocalExpansionData.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP hPNotMem2 h => hPNotMem2 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := logNorm_bounds_padic_weights M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine forMostGoodPrimes_mono S (forMostGoodPrimes_of_weight S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNormNeZero : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hLogNormPow : logNorm2 (u ^ G) = G * logNorm2 u := by
      simp only [logNorm2, map_pow, logHeight_pow2 hNormNeZero]
      ring
    refine ⟨hLogNormPow, ?_⟩
    have hPadicLe : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dim_pos3 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hPadicLe) hd.le).trans hg
    have hLogBound28 : Real.log (P.1 : ℕ) ≤ S.logP2 := (S.hP P hP).2
    have hLogPNonneg : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.logP2 :=
      (mul_le_of_le_one_left hLogPNonneg hle).trans hLogBound28
    rw [logNormAwayFrom, hLogNormPow, map_pow, padic_val_int_pow]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end ArithmeticCore.NumberFields.SlopeEstimates
