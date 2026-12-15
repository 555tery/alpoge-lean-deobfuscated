/- Reading edition
Shows that for a single-member reduced basis family with growth and size bounds, each
successive scale at the smallest weight level is at least exp(−J/m) for any admissible
positive m.
-/

module
public import P.Arithmetic.B.BranchScalingHeightEstimate
public import P.Arithmetic.Q.QuantitativeUniformScalingParameters
public import P.Arithmetic.T.TraceAndChartPatternSizeBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ}

theorem ReducedBasisFamily.PolynomialSizeBound.exp_neg_le_lam_fourfold_degree (hΓ : IsWittGluingLogBound Γ) (hs :
    s.Admissible5) (hb : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Unit} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (hIndexJ : (jump2^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (weightSpaceDimension s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := jump2^[7] Γ
  have hH : Good H := hG.jump_iterate_step_bounded 7
  have hAtomCount2 : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_size
  by_contra hlt
  obtain ⟨R, A, hR, hA, hFourK⟩ := hV.exists_uniform_scaling_parameters hG hb hd hm hmb
  have hJ1 : ((jump2 Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hAtomCount2) hIndexJ
    exact_mod_cast hG.le_jump_iterate_of_le_count (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := hFourK () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.exists_shift_chain_witness hT (not_le.1 hlt).le root
  have hMulAux6 : b ≤ H b := (hH.lowerTail b).le
  have hb2 : b ≤ H^[2] b := hH.le_growth_iterate 2 b
  have hBalance : R ≤ H b := hG.le_jump_iterate_of_le_count (k := 1) hR (by norm_num)
  have hLogNonneg3 : A ≤ H b := hG.le_jump_iterate_of_le_count (k := 1) hA (by norm_num)
  have hSqrtLe3 : s.PolynomialSizeBound (H b) := hb.mono hMulAux6
  have hInd2 : ∀ {x : ℕ}, x ≤ jump2 Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.le_succ_iterate_of_le_jump_level (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.height_lt_iterated_jump_mul_size hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (hInd2 (τ.card_chart_pairs_le_jump hG hSqrtLe3)) (hInd2 (τ.card_family_le_jump hG hSqrtLe3 hBalance))
    ((τ.selection_size_bound hG hSqrtLe3 hBalance hLogNonneg3 hτ).mono (hInd2 le_rfl)) rfl (fun _ => rfl)
  have hLower25 : H^[100] (H^[2] b) ≤ jump2^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.le_next_jump_of_billion_iterates (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLower25) hAtomCount2) hIndexJ
  exact absurd hlt' (not_lt.2 this)

end ArithmeticCore.FrobeniusProjectiveFiltration
