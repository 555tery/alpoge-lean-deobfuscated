/- Reading edition
Uses upper triangular support, row and column degree bounds, and a lower bound on trailing
row totals to bound diagonal Witt exponents from below.
-/

import P.Arithmetic.T.TriangularDiagonalAndClearedWittBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory.CoordinateModels.WittPolynomials
open Finset

private lemma weight_eq_sum3 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma slotDegree_below_diag_eq_zero {p m N : ℕ} (I : WittMultiIndex fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    slotDegree p I (i, k) = 0 := by
  unfold slotDegree
  rw [weight_eq_sum3]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have hWitness : I v = 0 := by
      by_contra hNonzero
      have := hsupp v (Finsupp.mem_support_iff.2 hNonzero)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [hWitness]
  · simp

private lemma slotDegree_diag_le {p m N : ℕ} (I : WittMultiIndex fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    slotDegree p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : CoordIndex (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold slotDegree
  rw [weight_eq_sum3, weight_eq_sum3, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma card_filter_ge_le (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma diag_entry_lower_bound {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (hRowSum2 : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (hUpperZero : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with hS4
  set approxShiftWithLevel := univ.filter fun r : Fin N => i < r with hUpperDef
  set Lower := S.filter fun r => r < i with hLowerDef2
  have hiS : i ∈ S := by simp [S, hi]
  have hNotMem12 : i ∉ approxShiftWithLevel := by simp [approxShiftWithLevel]
  have hErase : S.erase i = Lower ∪ approxShiftWithLevel := by
    ext r
    simp only [S, Lower, approxShiftWithLevel, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hNonzero, hr⟩
      rcases lt_or_gt_of_ne hNonzero with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint Lower approxShiftWithLevel := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Lower, approxShiftWithLevel, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have hSumSplit3 : ∑ k, t i k = t i i + ∑ k ∈ approxShiftWithLevel, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [approxShiftWithLevel, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [approxShiftWithLevel, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have hSumRestrict : ∀ r ∈ approxShiftWithLevel, ∑ k, t r k = ∑ k ∈ approxShiftWithLevel, t r k := by
    intro r hr
    simp only [approxShiftWithLevel, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [approxShiftWithLevel, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ approxShiftWithLevel, t i k + ∑ r ∈ approxShiftWithLevel, ∑ k, t r k ≤ approxShiftWithLevel.card * P := by
    rw [sum_congr rfl hSumRestrict]
    calc ∑ k ∈ approxShiftWithLevel, t i k + ∑ r ∈ approxShiftWithLevel, ∑ k ∈ approxShiftWithLevel, t r k
        = ∑ r ∈ insert i approxShiftWithLevel, ∑ k ∈ approxShiftWithLevel, t r k := by rw [sum_insert hNotMem12]
      _ ≤ ∑ r, ∑ k ∈ approxShiftWithLevel, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ approxShiftWithLevel, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ approxShiftWithLevel, P := sum_le_sum fun k _ => hcol k
      _ = approxShiftWithLevel.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ Lower, ∑ k, t r k ≤ Lower.card * P := by
    calc ∑ r ∈ Lower, ∑ k, t r k ≤ ∑ _r ∈ Lower, P := sum_le_sum fun r _ => hRowSum2 r
      _ = Lower.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ Lower, ∑ k, t r k + ∑ r ∈ approxShiftWithLevel, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, hErase, sum_union hdisj]
  have hcard : Lower.card + approxShiftWithLevel.card + 1 ≤ N - j := by
    have h1 := card_filter_ge_le N j
    have h2 := card_erase_add_one hiS
    rw [hErase, card_union_of_disjoint hdisj] at h2
    rw [← hS4] at h1
    omega
  have hmul : (Lower.card + approxShiftWithLevel.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, hSumSplit3] at hUpperZero
  nlinarith

theorem diagonal_weight_bound : TriangularDiagonalExponentBound := by
  intro p _ m N j T y I hsupp hW hRowSum2 hcol hUpperZero i hi
  have key : T * p ^ m ≤ slotDegree p I (i, i) + y * p ^ m :=
    diag_entry_lower_bound (fun r k => slotDegree p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => slotDegree_below_diag_eq_zero I hsupp h) hRowSum2 hcol (by rw [← mul_assoc]; exact hUpperZero) i hi
  have hd := slotDegree_diag_le (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end ArithmeticCore.FixedDegree2
