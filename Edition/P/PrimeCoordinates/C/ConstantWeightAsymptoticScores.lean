/- Reading edition
Uses even approximations to constant weights to derive explicit asymptotic score formulas,
continuity, and bounds for sets of two or three projective points.
-/

module

public import P.PrimeCoordinates.L.LimitDensitiesOfFrobeniusExpansions
public import P.PrimeCoordinates.F.FrobeniusReductionOfThreePointScores
public import P.PrimeCoordinates.T.ThreePointProjectiveInvolution

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores

def level2 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem wt_const_eq (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => level2 p ω e := rfl

theorem even_roundedWeight (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (level2 p ω e) := even_two_mul _

theorem roundedWeight_le_scaled (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (level2 p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [level2]
  push_cast at h ⊢
  linarith

theorem scaled_lt_roundedWeight_add_two (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < level2 p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [level2]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem prime_pow_real_pos2 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_const_div_prime_pow (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_roundedWeight_div_prime_pow (ω : ℝ≥0) : Tendsto (fun e => (level2 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hSubDivPowTendsto : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_div_prime_pow (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hSubDivPowTendsto tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (prime_pow_real_pos2 e)]
    linarith [scaled_lt_roundedWeight_add_two p ω e]
  · rw [div_le_iff₀ (prime_pow_real_pos2 e)]
    linarith [roundedWeight_le_scaled p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem exists_maximizing_pair_seq : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsMaximizingPair (fun _ => level2 p ω e) N (f e) (g e) := by
  choose f g h using fun e => exists_maximizing_nonneg (fun _ => level2 p ω e) (fun _ => even_roundedWeight p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem asymptoticScore_le_of_pair_bound {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (diagonalPairScore (fun _ => level2 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (uniformLimitDensity N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := exists_maximizing_pair_seq N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_const_div_prime_pow (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (limitDensity_spec N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (prime_pow_real_pos2 e), add_mul, div_mul_cancel₀ _ (prime_pow_real_pos2 e).ne']
  exact h e _ _ (hfg e).1

theorem score_and_eval_of_positive_formula (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (uniformLimitDensity N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ squareInterp N ω = id := by
  have hValEq14 : projectivePairEval (1 : (ZMod p)[X]) X = id := by simpa using projectivePairEval_one_X_prime_pow (p := p) 0
  rw [← hValEq14]
  refine limitDensity_of_coprime N (fun _ => ω) isCoprime_one_left h ?_
  have hl := tendsto_roundedWeight_div_prime_pow (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := prime_pow_real_pos2 (p := p) e
  rw [wt_const_eq, map_one, expand_X, diagonalScore_one_X_prime_pow]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem continuous_asymptoticScore : Continuous fun ω : ℝ≥0 => (uniformLimitDensity N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using limitDensity_lipschitz N (fun _ => x) fun _ => y

theorem asymptoticScore_eq_on_closed_interval {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (uniformLimitDensity N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have hClosedEqualitySet : IsClosed {x : ℝ≥0 | (uniformLimitDensity N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (continuous_asymptoticScore N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact hClosedEqualitySet.closure_subset_iff.2 (fun x hx => (score_and_eval_of_positive_formula N x (h x hx)).1) hω

theorem asymptoticScore_eq_zero_of_card_two (h2 : N.card = 2) : (uniformLimitDensity N ω : ℝ) = 0 := by
  refine le_antisymm (asymptoticScore_le_of_pair_bound N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := diagonalScore_nonpos_of_card_two (level2 p ω e) h2 h
  simpa using this

theorem asymptoticScore_eq_of_weight_le_one (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (uniformLimitDensity N ω : ℝ) =
    N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [asymptoticScore_eq_zero_of_card_two N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have hCardNPos : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one hCardNPos]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' hCardNPos]
  rw [asymptoticScore_eq_on_closed_interval N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' hCardNPos] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem asymptoticScore_card_three_upper (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (uniformLimitDensity N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hOmegaLeFourThirds : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [asymptoticScore_eq_on_closed_interval N ω huv (fun x hx => ?_) ⟨h₁, hOmegaLeFourThirds⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem roundedWeight_gap_le_six (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * level2 p ω e) : 4 * (p : ℝ) ^ j - 3 * level2 p ω e ≤ 6 := by
  have hq := prime_pow_real_pos2 (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * level2 p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [roundedWeight_le_scaled p ω e])
  linarith [scaled_lt_roundedWeight_add_two p ω e]

theorem asymptoticScore_le_of_no_pow_window (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (uniformLimitDensity N ω : ℝ) ≤ 3 * ω / 5 := by
  refine asymptoticScore_le_of_pair_bound N ω (c := 6) fun e f g hfg => ?_
  have hle := roundedWeight_le_scaled p ω e
  rcases three_point_score_le_or_frobenius (level2 p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (diagonalPairScore (fun _ => level2 p ω e) N f g : ℝ) ≤ 3 * level2 p ω e := by exact_mod_cast hb
    linarith
  · have hb := (three_point_score_mul_X_pow_le (level2 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (diagonalPairScore (fun _ => level2 p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * level2 p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [roundedWeight_gap_le_six ω h hj]

theorem exists_positive_pair_of_score_pos (h : 0 < uniformLimitDensity N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < diagonalPairScore (fun _ => a) N f g ∧ projectivePairEval f g = squareInterp N ω := by
  obtain ⟨f, g, hfg⟩ := exists_maximizing_pair_seq N ω
  obtain ⟨hlim, hValEq14⟩ := limitDensity_spec N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < uniformLimitDensity N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (hValEq14 h)).exists
  refine ⟨level2 p ω e, f e, g e, even_roundedWeight p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (prime_pow_real_pos2 e)).1 he₁

end AuxiliaryTheory.PrimeCoordinates.ProjectivePairScores
