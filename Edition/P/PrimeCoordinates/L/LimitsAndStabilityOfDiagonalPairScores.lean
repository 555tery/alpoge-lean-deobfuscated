/- Reading edition
Uses prime-power expansion and even weight approximations to prove convergence of
normalized maximal scores and eventual agreement of maximizing projective maps when the
limit is positive.
-/

module

public import P.PrimeCoordinates.D.DiagonalPairScoreGapAndPrimeExpansion

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DiagonalPairOptimization

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section BasicProperties
theorem diagonalPairScore_expand_prime_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : diagonalPairScore (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * diagonalPairScore a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := diagonalPairScore_expand_prime (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem projectivePairEval_expand_prime_pow (f g : (ZMod p)[X]) (j : ℕ) :
    projectivePairEval (expand _ (p ^ j) f) (expand _ (p ^ j) g) = projectivePairEval f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, projectivePairEval_expand_prime, ih]

theorem maximizingPair_expand_prime_pow (ha : ∀ v, Even (a v)) (h : IsMaximizingPair a N f g) (j : ℕ) :
    IsMaximizingPair (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := maximizingPair_expand_prime (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem max_score_mul_prime_pow (ha : ∀ v, Even (a v)) (j : ℕ) : maxDiagonalScore (fun v => p ^ j * a v) N =
    p ^ j * maxDiagonalScore a N := by
  obtain ⟨f, g, h, -⟩ := exists_maximizing_nonneg a ha N
  rw [maxDiagonalScore_eq_of_maximizing (maximizingPair_expand_prime_pow ha h j), diagonalPairScore_expand_prime_pow,
      maxDiagonalScore_eq_of_maximizing h]
end BasicProperties

section RescaledSpace
theorem prime_pow_real_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem normalized_diff_le_of_scaled_diff_le {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := prime_pow_real_pos (p := p) e
  have hj := prime_pow_real_pos (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (prime_pow_real_pos (p := p) (e + j)), ← abs_div, abs_of_pos (prime_pow_real_pos (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (prime_pow_real_pos _).le
  exact_mod_cast h

theorem normalized_max_score_diff_le (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(maxDiagonalScore a' N : ℝ) / p ^ (e + j) - maxDiagonalScore a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalized_diff_le_of_scaled_diff_le ?_
  rw [← max_score_mul_prime_pow ha j]
  exact maxDiagonalScore_diff_le ha' fun v => (ha v).mul_left _

theorem normalized_expanded_score_diff_le (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(diagonalPairScore a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - diagonalPairScore a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine normalized_diff_le_of_scaled_diff_le ?_
  rw [← diagonalPairScore_expand_prime_pow]
  exact abs_diagonal_score_sub_le _ _ N _ _
end RescaledSpace

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem even_wt (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem weaken_factorial_parameter (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (prime_pow_real_pos e), wt]
  push_cast at h ⊢
  linarith

theorem weight_sub_error_le_normalized_wt (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (prime_pow_real_pos e), wt]
  push_cast at h ⊢
  linarith

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_normalized_wt (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_prime_pow (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e =>
      weight_sub_error_le_normalized_wt ω e v) fun e => weaken_factorial_parameter ω e v

omit [Fact p.Prime] in
theorem wt_mul_prime (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem tendsto_sequence (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendsto_sum_abs_normalized_wt_sub (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendsto_normalized_wt ω v).comp (tendsto_sequence e)

theorem tendsto_sum_abs_normalized_wt_diff (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendsto_normalized_wt ω v).sub (tendsto_normalized_wt ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem exists_normalized_max_score_limit (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (tendsto_const_div_prime_pow _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (normalized_max_score_diff_le (even_wt ω e) (even_wt ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (prime_pow_real_pos e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [weaken_factorial_parameter ω e v, weight_sub_error_le_normalized_wt ω e v,
        weaken_factorial_parameter ω (e + j) v, weight_sub_error_le_normalized_wt ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (prime_pow_real_pos e).le
    obtain ⟨f, g, h, h0⟩ := exists_maximizing_nonneg _ (even_wt ω e) N
    rw [maxDiagonalScore_eq_of_maximizing h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem eventually_eval_eq_of_score_gap (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < diagonalPairScore a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, projectivePairEval (F m) (G m) = projectivePairEval f g := by
  obtain ⟨j₀, hEventuallyLt⟩ := eventually_atTop.1 ((tendsto_sum_abs_normalized_wt_sub ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := hEventuallyLt j (by omega)
  have h2 := (abs_le.1 (normalized_expanded_score_diff_le (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (diagonalPairScore (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← projectivePairEval_expand_prime_pow f g j]
  refine eval_eq_of_positive_score (even_wt ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos _)).1 h3

theorem exists_stable_eval_of_pos_limit {δ : ℝ} (hδ : Tendsto (fun e => (maxDiagonalScore (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, projectivePairEval (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendsto_sum_abs_normalized_wt_sub (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := exists_maximizing_nonneg _ (even_wt ω e) N
  rw [maxDiagonalScore_eq_of_maximizing h] at he
  exact ⟨projectivePairEval f g, fun F G hFG => eventually_eval_eq_of_score_gap ω h.1 he hFG⟩

theorem exists_maximizing_pair_seq (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsMaximizingPair (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => exists_maximizing_nonneg _ (even_wt ω m) N
  exact ⟨F, G, h⟩
end Limit

end AuxiliaryTheory.PrimeCoordinates.DiagonalPairOptimization
