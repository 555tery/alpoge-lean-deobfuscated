/- Reading edition
Defines the limiting normalized count for weighted pairs of polynomials under Frobenius
expansion together with a limiting slope map, proving Lipschitz bounds, an upper bound,
separation and scaling by p.
-/

module

public import P.PrimeCoordinates.P.PairScoreMaximizers
import P.PrimeCoordinates.L.LimitsAndStabilityOfDiagonalPairScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section Real
variable {p : ℕ} [Fact p.Prime]
theorem exists_limit_density (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (diagonalPairScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := DiagonalPairOptimization.exists_normalized_max_score_limit ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (diagonalPairScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [DiagonalPairOptimization.maxDiagonalScore_eq_of_maximizing (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := DiagonalPairOptimization.exists_stable_eval_of_pos_limit ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def limitDensity (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (exists_limit_density N ω).choose
def limitSlopeMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_limit_density N ω).choose_spec.choose
abbrev uniformLimitDensity (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limitDensity N fun _ => ω
abbrev squareInterp (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := limitSlopeMap N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem limitDensity_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsMaximizingPair (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (diagonalPairScore (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limitDensity N ω)) ∧
      (0 < limitDensity N ω → ∀ᶠ e in atTop, projectivePairEval (f e) (g e) = limitSlopeMap N ω) :=
  (exists_limit_density N ω).choose_spec.choose_spec f g h
private theorem tendsto_minCount_limitDensity : Tendsto (fun e => (DiagonalPairOptimization.maxDiagonalScore
    (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limitDensity N ω)) := by
  obtain ⟨F, G, h⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω N
  exact (limitDensity_spec N ω F G h).1.congr fun e => by rw [DiagonalPairOptimization.maxDiagonalScore_eq_of_maximizing (h e)]
theorem limitDensity_of_coprime {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (diagonalPairScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (limitDensity N ω : ℝ) = δ ∧ limitSlopeMap N ω = projectivePairEval f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < diagonalPairScore (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (DiagonalPairOptimization.prime_pow_real_pos e)).1 he
  have hLimitEq : (limitDensity N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_minCount_limitDensity N ω) hl ?_
    filter_upwards [hp] with e he
    rw [DiagonalPairOptimization.maxDiagonalScore_eq_of_maximizing (DiagonalPairOptimization.maximizingPair_of_score_pos
        (DiagonalPairOptimization.even_wt ω e) (hc e) he)]
  refine ⟨hLimitEq, ?_⟩
  obtain ⟨F, G, hFG⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω N
  have h0 : 0 < limitDensity N ω := NNReal.coe_pos.1 (hLimitEq ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((limitDensity_spec N ω F G hFG).2 h0).and hp).exists
  rw [← h1, DiagonalPairOptimization.eval_eq_of_positive_score (DiagonalPairOptimization.even_wt ω e) (hFG e) (hc e) h2,
      DiagonalPairOptimization.projectivePairEval_expand_prime_pow]
theorem limitDensity_lipschitz : |(limitDensity N ω : ℝ) - limitDensity N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_minCount_limitDensity N ω).sub (tendsto_minCount_limitDensity N ω')).abs
      (DiagonalPairOptimization.tendsto_sum_abs_normalized_wt_diff ω ω')
    fun e => DiagonalPairOptimization.normalized_max_score_diff_le (DiagonalPairOptimization.even_wt ω' e)
        (DiagonalPairOptimization.even_wt ω e) e 0
theorem limitDensity_of_slope_ne (h : limitSlopeMap N ω ≠ limitSlopeMap N ω') :
    min (limitDensity N ω) (limitDensity N ω') = 0 ∨ (limitDensity N ω : ℝ) + limitDensity N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω N
  obtain ⟨F', G', hFGSpec⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω' N
  obtain ⟨t, hφ⟩ := limitDensity_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := limitDensity_spec N ω' F' G' hFGSpec
  refine le_of_tendsto_of_tendsto (t.add t') (DiagonalPairOptimization.tendsto_sum_abs_normalized_wt_diff ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he hOneLeE4
  have hle := (DiagonalPairOptimization.eval_eq_or_score_le_neg_max (DiagonalPairOptimization.even_wt ω' e)
      (hFGSpec e) (hFG e).1).resolve_left
    fun hEq => h (he.symm.trans (hEq.symm.trans hOneLeE4))
  have hle' : (diagonalPairScore (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(diagonalPairScore (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (DiagonalPairOptimization.prime_pow_real_pos e).le
  have hlip := DiagonalPairOptimization.normalized_expanded_score_diff_le (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem limitDensity_le_sum : limitDensity N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (limitDensity_spec N ω F G hFG).1 fun e => ?_
  have h : (diagonalPairScore (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast DiagonalPairOptimization.diagonalPairScore_le_sum_weights (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (DiagonalPairOptimization.prime_pow_real_pos e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => DiagonalPairOptimization.weaken_factorial_parameter ω e v
theorem limitDensity_mul_prime : limitDensity N (fun v => p * ω v) = p * limitDensity N ω ∧
    (0 < limitDensity N ω → limitSlopeMap N (fun v => p * ω v) = limitSlopeMap N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := DiagonalPairOptimization.exists_maximizing_pair_seq ω N
  obtain ⟨t, hφ⟩ := limitDensity_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := limitDensity_spec N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => DiagonalPairOptimization.wt_mul_prime ω e ▸ hFG (e + 1)
  have hδ : limitDensity N (fun v => p * ω v) = p * limitDensity N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [DiagonalPairOptimization.wt_mul_prime, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end AuxiliaryTheory.PrimeCoordinates
