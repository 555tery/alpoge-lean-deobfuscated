/- Reading edition
Combines height growth estimates with a double exponential lower bound for the descent
projective bound to establish the stated height iteration estimate.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace HeightIterationEstimate

private theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem family_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height2 c := by
  unfold height2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)]

private theorem height_add_scaled_le (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem double_exp_le_iteration_size (hTowerBound6 : ProjectiveBoundDominatesInput) (d L : ℕ) : 2 ^ 2 ^ L ≤ descentProjectiveBound d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (hTowerBound6 d _)

end HeightIterationEstimate

open HeightIterationEstimate in
theorem height_iteration_component : HeightIterationEstimate := by
  intro _ hnext hCompare hTowerBound6 hDegTau hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize hCoeffCondition hL hErrorBound hPhiAux
  have hrel : HasBoundedRelation (descentProjectiveBound d L) (descentProjectiveBound d L * height2 c) (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e) :=
    hCompare k F d n L x₀ 𝓛 c hd h0 h1 hsize hCoeffCondition (by omega) hL hErrorBound hPhiAux
  obtain ⟨hNextSize, c', hsz', hst', hs', hNextSpec⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (double_exp_le_iteration_size hTowerBound6 d L) hsize) hCoeffCondition hrel
  refine ⟨hNextSize, c', by omega, hmono _ _ hNextSize _ _ (hDegTau d L) hsz', hst', ?_⟩
  exact hNextSpec.trans (height_add_scaled_le _ d (family_height_nonneg c))

end ArithmeticCore.FixedDegree2
