/- Reading edition
Bounds combinatorial expressions by iterates of a growth function and identifies the sum
of local logarithmic products with the sum of individual heights.
-/

module
public import P.Consequences.L.LocalBoundsForFrameExpansionsPart2
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
open NumberField Height Module ArithmeticCore.V.Vojta

variable {G : ℕ → ℕ}

theorem iterate_mono2 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (growth_closure_properties_hold G hG).2.2.2.1 i j b b' hij hb

theorem iterate_le_of_iteratedLift {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (growth_closure_properties_hold G hIndexJ.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : jump2 G b ≤ G' b := by simpa using hIndexJ.2 b
  exact ((iterate_mono2 hIndexJ.1 hi le_rfl).trans h1).trans h2

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : AlgOfSize2 m y x)
    (hm : m ≤ m') : AlgOfSize2 m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem arith_le_iterate_succ (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (growth_closure_properties_hold G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_mono2 hG hij le_rfl)

private theorem small (hG : Good G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (iterate_mono2 hG (i := 0) (by norm_num) le_rfl)
  · have := (growth_closure_properties_hold G hG).2.2.2.2.2.1 b
    omega

theorem expansion_count_le_twenty_iterates (hG : Good G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (arith_le_iterate_succ hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (arith_le_iterate_succ hG a1 one).2.2.2
  have hMulLeftLe : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have hMulRightLe : P + 1 ≤ G^[4] g := (arith_le_iterate_succ hG hP one).1
  have b1 : (r + 2) ^ n ≤ G^[5] g := (arith_le_iterate_succ hG a2 hMulLeftLe).2.2.1
  have b2 : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (arith_le_iterate_succ hG (lift hG a1 (by norm_num)) a3).2.1
  have first_index_card_le_two_pow_T : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (arith_le_iterate_succ hG b2 b1).2.1
  have first_construction_cost_le_size : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (arith_le_iterate_succ hG first_index_card_le_two_pow_T (lift hG hMulRightLe (by norm_num))).2.1
  exact lift hG first_construction_cost_le_size (by norm_num)

theorem four_mul_mul_le_iterate_five (hG : Good G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (arith_le_iterate_succ hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (arith_le_iterate_succ hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem double_degree_bound_le_eight_iterates (hG : Good G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (arith_le_iterate_succ hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (arith_le_iterate_succ hG c1 (lift hG hg (by norm_num))).1
  have finiteness_branch_of_auxiliary_results : n * (g + 1 + g) ≤ G^[6] (g + d) :=
      (arith_le_iterate_succ hG (lift hG hn' (by norm_num)) c2).2.1
  have slotLabels : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (arith_le_iterate_succ hG (lift hG hd
      (by norm_num)) finiteness_branch_of_auxiliary_results).2.1
  exact (arith_le_iterate_succ hG (lift hG two (by norm_num)) slotLabels).2.1

theorem log_local_product_eq_sum_pos_log {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (localCoefficientProduct w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold localCoefficientProduct
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem sum_log_local_product_eq_sum_heights {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (localCoefficientProduct v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (localCoefficientProduct w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [log_local_product_eq_sum_pos_log, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have hFirst : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at hFirst ⊢
      simp [hFirst]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
