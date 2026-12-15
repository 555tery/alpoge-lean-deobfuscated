/- Reading edition
Combines denominator clearing with integral model construction and enlarges the size bound
to obtain a model controlled by degree, field degree, and coefficient heights.
-/

import P.ExplicitBounds.I.IntegralModelAndPointHeightTransfer

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

private def BoundedMonicModel.enlargeHeightBound {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (M : BoundedMonicModel K δ Λ)
    (h : Λ ≤ Λ') :
    BoundedMonicModel K δ Λ' where
  __ := M
  sized := by
    have w : ∀ {P : (𝓞 K)[X][X]} {n : ℕ}, HasBivariateSizeBound P n Λ → HasBivariateSizeBound P n Λ' :=
      fun hP => ⟨hP.1, fun k => ⟨(hP.2 k).1, fun j => ((hP.2 k).2 j).trans h⟩⟩
    exact ⟨w M.sized.1, w M.sized.2.1, w M.sized.2.2.1, w M.sized.2.2.2⟩

private theorem height_bound_le_fourteenth_power_mul (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1) ≤
        ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 1 ≤ H + 1 := by linarith
  have ha : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
  have hL : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1 ≤ 3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h1 : 1 ≤ (d : ℝ) * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
      have : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
      have : (1 : ℝ) ≤ d * ((δ : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have h2 : (d : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by gcongr
    nlinarith
  have hb : (δ : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
  have hFifteenDLeCube : 15 * (d : ℝ) ≤ ((δ : ℝ) * d + 2) ^ 3 := by
    have h1 : (d : ℝ) + 2 ≤ (δ : ℝ) * d + 2 := by nlinarith
    have h2 : ((d : ℝ) + 2) ^ 3 ≤ ((δ : ℝ) * d + 2) ^ 3 := by gcongr
    nlinarith [sq_nonneg (d : ℝ)]
  have hEleventhPowLe : ((δ : ℝ) + 2) ^ 11 ≤ ((δ : ℝ) * d + 2) ^ 11 := by gcongr
  calc 5 * ((δ : ℝ) + 2) ^ 9 * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + 1)
      ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1)) := by gcongr
    _ = (15 * d) * ((δ : ℝ) + 2) ^ 11 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * d + 2) ^ 3 * ((δ : ℝ) * d + 2) ^ 11 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * d + 2) ^ 14 * (H + 1) := by ring

theorem conclusion_of_existence_witness : ExistsBoundedModelWithHeightControl := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, G₀, hm, hG₀, -, hGZeroAux⟩ := exists_bounded_integral_multiple2 G δ H hδ hH
  have hHNonneg : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show StatementData.ht (0 : K) = 0 by simp [StatementData.ht, Height.logHeight₁_zero]] at h
  have hδ1 : 1 ≤ δ := (nested_natDegree_pos_of_large_height hG).trans_le ((nested_natDegree_le_totalDegree G).trans hδ)
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hL : 0 ≤ 2 * (finrank ℚ K : ℝ) * ((δ : ℝ) + 1) ^ 2 * (H + 1) :=
    mul_nonneg (by positivity) (by linarith)
  obtain ⟨M, Ω, _, _, C, y, g, hgen, hGenus, hg2, hGenusAux, hPeriod⟩ :=
    exists_model_of_integral_multiple δ K i G H hδ hG hH G₀ (m : K) (by exact_mod_cast hm.ne') hG₀ _ hL hGZeroAux
  exact ⟨M.enlargeHeightBound (height_bound_le_fourteenth_power_mul δ (finrank ℚ K) hδ1 hd H hHNonneg), Ω,
      inferInstance, inferInstance, C, y, g,
      hgen, hGenus, hg2,
    hGenusAux, hPeriod⟩

end ArithBounds.FunctionFieldReduction
