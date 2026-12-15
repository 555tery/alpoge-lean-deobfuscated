/- Reading edition
Counts primes where a weight exceeds ε using log P ≥ 1/2 and bounds the number of prime
factors. Partitions a set of primes into disjoint blocks whose log-products lie in [T − L,
T].
-/

module

public import Mathlib

@[expose] public section

open Finset

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition

theorem half_le_log_prime {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP.two_le
  have := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

theorem card_large_weights_le (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  set F := S.filter fun P => ε < f P
  have hHalfEpsLeFLog : ∀ P ∈ F, ε / 2 ≤ f P * Real.log P := fun P hP => by
    rw [mem_filter] at hP
    have hl := half_le_log_prime (hS P hP.1)
    nlinarith [h0 P hP.1]
  have lower : (F.card : ℝ) * (ε / 2) ≤ ∑ P ∈ F, f P * Real.log P := by
    simpa [nsmul_eq_mul] using card_nsmul_le_sum F _ _ hHalfEpsLeFLog
  have upper : ∑ P ∈ F, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ S)
    intro P hP _
    exact mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  nlinarith

theorem card_primeFactors_le {u : ℤ} (h0 : u ≠ 0) {T : ℝ} (hu : (|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card : ℝ) ≤ 2 * T := by
  set F := u.natAbs.primeFactors
  have hF : ∀ P ∈ F, (P : ℝ) ≠ 0 := fun P hP => Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hP).ne_zero
  have hdvd : (∏ P ∈ F, P) ≤ u.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Nat.prod_primeFactors_dvd _)
  have hle : (∏ P ∈ F, (P : ℝ)) ≤ Real.exp T := by
    calc (∏ P ∈ F, (P : ℝ)) = ((∏ P ∈ F, P : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (u.natAbs : ℝ) := by exact_mod_cast hdvd
      _ = (|u| : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ Real.exp T := hu
  have hpos : 0 < ∏ P ∈ F, (P : ℝ) := prod_pos fun P hP => lt_of_le_of_ne (Nat.cast_nonneg P) (hF P hP).symm
  have hsum : ∑ P ∈ F, Real.log P ≤ T := by
    rw [← Real.log_prod hF]
    exact (Real.log_le_iff_le_exp hpos).2 hle
  have hHalfCardLeLogSum : (F.card : ℝ) * (1 / 2) ≤ ∑ P ∈ F, Real.log P := by
    simpa [nsmul_eq_mul] using
      card_nsmul_le_sum F (fun P => Real.log P) (1 / 2) fun P hP => half_le_log_prime (Nat.prime_of_mem_primeFactors hP)
  linarith

theorem exists_subset_sum_between {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, empty_subset _, ?_, ?_⟩ <;> simp only [sum_empty] at hS ⊢ <;> linarith
  | insert a S ha ih =>
    rw [sum_insert ha] at hS
    rcases le_or_gt T (∑ b ∈ S, f b) with hle | hlt
    ·
      obtain ⟨B, hBS, hB⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) hle
      exact ⟨B, fun x hx => mem_insert_of_mem (hBS hx), hB⟩
    ·
      have := hf a (mem_insert_self a S)
      exact ⟨S, fun x hx => mem_insert_of_mem hx, by linarith, hlt.le⟩

theorem exists_disjoint_subsets_card {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  have hc : Fintype.card (Fin m × Fin k) ≤ Fintype.card S := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let g : Fin m × Fin k → α := fun p => (e p : α)
  have hg : Function.Injective g := fun p q hpq => e.injective (Subtype.ext hpq)
  refine ⟨fun b => univ.image fun j => g (b, j), ?_, ?_, ?_⟩
  · intro b x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (e (b, j)).property
  · intro b b' hbb'
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_univ, true_and] at hx hx'
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨j', hj'⟩ := hx'
    exact hbb' (Prod.mk.inj (hg hj')).1.symm
  · intro b
    rw [card_image_of_injective _ fun j j' hjj' => (Prod.mk.inj (hg hjj')).2, card_univ, Fintype.card_fin]

theorem exists_disjoint_prime_blocks (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hLogBound28 : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  set k := ⌈2 * T⌉₊
  have hMKLeCard : m * k ≤ S.card := by
    have hk : (k : ℝ) ≤ 2 * T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have : ((m * k : ℕ) : ℝ) ≤ S.card := by
      push_cast
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact_mod_cast this
  obtain ⟨Q, hQSubset, hdisj, hQ⟩ := exists_disjoint_subsets_card S hMKLeCard
  have hTLeLogSum : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := by
    intro b
    have h1 : ((Q b).card : ℝ) * (1 / 2) ≤ ∑ P ∈ Q b, Real.log P := by
      simpa [nsmul_eq_mul] using
        card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => half_le_log_prime (hS P (hQSubset b hP))
    rw [hQ b] at h1
    have := Nat.le_ceil (2 * T)
    linarith
  have hExistsSubsetLogBounds : ∀ b, ∃ B ⊆ Q b, T - L ≤ ∑ P ∈ B, Real.log P ∧ ∑ P ∈ B, Real.log P ≤ T := fun b =>
    exists_subset_sum_between (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => hLogBound28 P (hQSubset b hP)) (hTLeLogSum b)
  choose B hSubset31 hB using hExistsSubsetLogBounds
  refine ⟨B, fun b => (hSubset31 b).trans (hQSubset b), fun b b' h => (hdisj h).mono (hSubset31 b) (hSubset31 b'), fun b => ?_⟩
  have hCastPNeZero : ∀ P ∈ B b, (P : ℝ) ≠ 0 := fun P hP => Nat.cast_ne_zero.2 (hS P (hQSubset b (hSubset31 b hP))).ne_zero
  rw [Nat.cast_prod, Real.log_prod hCastPNeZero]
  exact hB b

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition
