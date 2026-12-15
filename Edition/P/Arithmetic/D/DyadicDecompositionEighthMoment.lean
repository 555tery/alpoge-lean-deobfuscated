/- Reading edition
Partitions [−N, N] into signed dyadic blocks, bounds the eighth moment on each block by
the representation count, and combines with partition and logarithm estimates to bound the
full-range eighth moment.
-/

module
public import P.Arithmetic.E.EighthMomentForCubicWeylSums

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

namespace FullRangeEighthMomentBound

def dyadicLevel (L : ℕ) (n : ℤ) : ℕ :=
  if n = 0 then 0 else if 0 < n then Nat.log 2 n.natAbs + 1 else Nat.log 2 n.natAbs + L + 2

def isDyadicBlock (N : ℕ) (Q : Finset ℤ) : Prop :=
  Q ⊆ {0} ∨ ∃ j : ℕ, 2 ^ j ≤ N ∧ Q ⊆ Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))

theorem two_pow_log_le_natAbs_lt {n : ℤ} (hn : n ≠ 0) :
    2 ^ Nat.log 2 n.natAbs ≤ n.natAbs ∧ n.natAbs < 2 * 2 ^ Nat.log 2 n.natAbs := by
  have h0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.natAbs
  rw [pow_succ] at this
  omega

theorem dyadic_level_lt_two_log_add_three {N : ℕ} {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    dyadicLevel (Nat.log 2 N) n < 2 * Nat.log 2 N + 3 := by
  rw [Finset.mem_Icc] at hn
  have hle : Nat.log 2 n.natAbs ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  unfold dyadicLevel
  split_ifs <;> omega

theorem dyadic_block_or_neg_of_level_eq {N : ℕ} {Q : Finset ℤ} {k : ℕ} (hQ : Q ⊆ Finset.Icc (-(N : ℤ)) N)
    (hk : ∀ n ∈ Q, dyadicLevel (Nat.log 2 N) n = k) :
    isDyadicBlock N Q ∨ isDyadicBlock N (Q.image fun n => -n) := by
  rcases Q.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have hlog : ∀ n ∈ Q, Nat.log 2 n.natAbs ≤ Nat.log 2 N := fun n hn =>
    Nat.log_mono_right (by have := Finset.mem_Icc.1 (hQ hn); omega)
  have hxFamily := Finset.mem_Icc.1 (hQ hx)
  by_cases hx0 : x = 0
  · refine Or.inl (Or.inl fun n hn => Finset.mem_singleton.2 ?_)
    have h1 := hk n hn
    have h2 := hk x hx
    unfold dyadicLevel at h1 h2
    split_ifs at h1 h2 <;> omega
  have hxb := two_pow_log_le_natAbs_lt hx0
  have hJMem : 2 ^ Nat.log 2 x.natAbs ≤ N := by omega
  have hl := hlog x hx
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine Or.inr (Or.inr ⟨Nat.log 2 x.natAbs, hJMem, fun m hm => ?_⟩)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := hlog n hn
    have hnNonneg : n < 0 ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold dyadicLevel at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := two_pow_log_le_natAbs_lt (by omega : n ≠ 0)
    rw [hnNonneg.2] at hnb
    rw [Finset.mem_Icc]
    omega
  · refine Or.inl (Or.inr ⟨Nat.log 2 x.natAbs, hJMem, fun n hn => ?_⟩)
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := hlog n hn
    have hnNonneg : 0 < n ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold dyadicLevel at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := two_pow_log_le_natAbs_lt (by omega : n ≠ 0)
    rw [hnNonneg.2] at hnb
    rw [Finset.mem_Icc]
    omega

theorem one_le_constant_of_count_bound {C : ℝ → ℝ} (hC : cubicSystemCountBound C) {ε : ℝ} (hε : 0 < ε) : 1 ≤ C ε := by
  have h := hC ε hε 1 le_rfl 4 4
  norm_num at h
  have hpos : 1 ≤ sumCubeFiberCard (Finset.Icc (1 : ℤ) 2) 4 4 := by
    unfold sumCubeFiberCard
    exact Finset.card_pos.2 ⟨fun _ => 1, by simp [Fin.sum_univ_four]⟩
  exact le_trans (by exact_mod_cast hpos) h

theorem count_le_of_dyadic_block {C : ℝ → ℝ} (hC : cubicSystemCountBound C) (hM : cubicCountMonotone) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) {Q : Finset ℤ} (hQ : isDyadicBlock N Q) (s c : ℤ) :
    (sumCubeFiberCard Q s c : ℝ) ≤ max (C ε) 0 * (N : ℝ) ^ ε := by
  rcases hQ with h | ⟨j, hj, h⟩
  · have h1 : sumCubeFiberCard Q s c ≤ 1 := by
      refine (hM _ _ s c h).trans ?_
      unfold sumCubeFiberCard
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hN1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    calc (sumCubeFiberCard Q s c : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le ((one_le_constant_of_count_bound hC hε).trans (le_max_left _ _)) hN1
  · calc (sumCubeFiberCard Q s c : ℝ) ≤ sumCubeFiberCard (Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))) s c := by
          exact_mod_cast hM _ _ s c h
      _ ≤ C ε * ((2 ^ j : ℕ) : ℝ) ^ ε := hC ε hε _ Nat.one_le_two_pow s c
      _ ≤ max (C ε) 0 * ((2 ^ j : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hε.le)
          (le_max_right _ _)

theorem eighth_moment_le_of_count_bound {Q : Finset ℤ} {R : ℝ} (hE : EighthMomentEnergyIdentity) (hR : ReflectionMomentInvariance)
    (h : (∀ s c, (sumCubeFiberCard Q s c : ℝ) ≤ R) ∨ ∀ s c, (sumCubeFiberCard (Q.image fun n => -n) s c : ℝ) ≤ R)
    (a : ℤ → ℂ) : ∫ t, ‖cubicWeylSum Q a t‖ ^ 8 ≤ R * coeffL2NormSq Q a ^ 4 := by
  rcases h with h | h
  · exact hE Q a R h
  have hQ : (Q.image fun n : ℤ => -n).image (fun n => -n) = Q := by
    rw [Finset.image_image]
    simp
  have hMass : coeffL2NormSq (Q.image fun n : ℤ => -n) (fun n => a (-n)) = coeffL2NormSq Q a := by
    unfold coeffL2NormSq
    rw [Finset.sum_image fun x _ y _ hxy => neg_inj.1 hxy]
    simp
  calc ∫ t, ‖cubicWeylSum Q a t‖ ^ 8
      = ∫ t, ‖cubicWeylSum ((Q.image fun n : ℤ => -n).image fun n => -n) a t‖ ^ 8 := by rw [hQ]
    _ = ∫ t, ‖cubicWeylSum (Q.image fun n : ℤ => -n) (fun n => a (-n)) t‖ ^ 8 := hR _ a
    _ ≤ R * coeffL2NormSq (Q.image fun n : ℤ => -n) (fun n => a (-n)) ^ 4 := hE _ _ R h
    _ = R * coeffL2NormSq Q a ^ 4 := by rw [hMass]

theorem sum_pow_four_le_pow_four_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 4 ≤ (∑ i ∈ s, f i) ^ 4 := by
  calc ∑ i ∈ s, f i ^ 4 ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ 3 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := Finset.single_le_sum hf hi
        have h2 := hf i hi
        calc f i ^ 4 = f i * f i ^ 3 := by ring
          _ ≤ f i * (∑ j ∈ s, f j) ^ 3 := by gcongr
    _ = (∑ i ∈ s, f i) ^ 4 := by rw [← Finset.sum_mul]; ring

end FullRangeEighthMomentBound

open FullRangeEighthMomentBound in
theorem full_range_eighth_moment_holds (hE : EighthMomentEnergyIdentity) (hS : EighthMomentPartitionBound) (hR :
    ReflectionMomentInvariance) (hM : cubicCountMonotone)
    (hL : LogFactorAbsorption) : FullRangeEighthMomentBound := by
  intro C hC ε hε N hN a
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, hRDef⟩ : ∃ R, R = max (C (ε / 2)) 0 * (N : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have hRBound : 0 ≤ R := hRDef ▸ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let P : Fin (2 * Nat.log 2 N + 3) → Finset ℤ := fun k =>
    (Finset.Icc (-(N : ℤ)) N).filter fun n => dyadicLevel (Nat.log 2 N) n = k
  have hsplit := hS (2 * Nat.log 2 N + 3) (Finset.Icc (-(N : ℤ)) N) P a
    (fun j k hjk => Finset.disjoint_filter.2 fun n _ h1 h2 => hjk (Fin.ext (h1.symm.trans h2)))
    (fun k => Finset.filter_subset _ _)
    (fun n hn => ⟨⟨dyadicLevel (Nat.log 2 N) n, dyadic_level_lt_two_log_add_three hn⟩, Finset.mem_filter.2 ⟨hn, rfl⟩⟩)
  have hUniform2 : ∀ k, ∫ t, ‖cubicWeylSum (P k) a t‖ ^ 8 ≤ R * coeffL2NormSq (P k) a ^ 4 := by
    intro k
    refine eighth_moment_le_of_count_bound hE hR ?_ a
    rw [hRDef]
    rcases dyadic_block_or_neg_of_level_eq (Q := P k) (k := k) (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.1 hn).2) with h | h
    · exact Or.inl (count_le_of_dyadic_block hC hM hε2 hN h)
    · exact Or.inr (count_le_of_dyadic_block hC hM hε2 hN h)
  have hMass : ∑ k, coeffL2NormSq (P k) a = coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a :=
    (Fin.sum_univ_eq_sum_range (fun k => ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter
      (fun n => dyadicLevel (Nat.log 2 N) n = k), ‖a n‖ ^ 2) _).trans
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_range.2 (dyadic_level_lt_two_log_add_three hn)) _)
  have hExpNeg : ∑ k, coeffL2NormSq (P k) a ^ 4 ≤ coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
    rw [← hMass]
    exact sum_pow_four_le_pow_four_sum _ _ fun k _ => Finset.sum_nonneg fun n _ => by positivity
  have hlog := hL (ε / 2) hε2 N hN
  have hconst : 14 / (ε / 2 * Real.log 2) = 28 / (ε * Real.log 2) := by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hconst] at hlog
  have hNe : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hN : (0 : ℝ) < N), add_halves]
  calc ∫ t, ‖cubicWeylSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8
      ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, ∫ t, ‖cubicWeylSum (P k) a t‖ ^ 8 := hsplit
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, R * coeffL2NormSq (P k) a ^ 4 := by
        gcongr with k
        exact hUniform2 k
    _ = ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * ∑ k, coeffL2NormSq (P k) a ^ 4) := by
        simp only [Finset.mul_sum]
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpNeg hRBound) (by positivity)
    _ ≤ (28 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ (ε / 2) * (R * coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_right hlog (mul_nonneg hRBound (by positivity))
    _ = (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0 * (N : ℝ) ^ ε *
          coeffL2NormSq (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
        rw [hNe, hRDef]
        ring

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
