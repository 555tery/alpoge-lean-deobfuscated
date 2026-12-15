/- Reading edition
Proves closeness invariance of elementary row updates, renaming inversion, and uniqueness
of depth-one signed-digit slots to cancel a single shift coordinate and deduce a depth-one
relative-shift bound.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates
import P.ExplicitBounds.M.MultiShearRenamingAndInvariance
import P.ExplicitBounds.E.ExistenceOfStageRepresentatives
import P.ExplicitBounds.R.ResidueApproximationLatticeBounds
import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
import P.PrimeCoordinates.R.RenamingSupportsAndConjugation

open scoped NNReal
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem rowComb_one_zero {σ : Type} [DecidableEq σ] (Z : σ → IntRandomVariable) (α γ : σ) :
    updateLinearCombination Z α γ 1 0 = Z := by
  simp [updateLinearCombination]

private theorem rowComb_preserves_close {σ : Type} [Finite σ] [DecidableEq σ] {Z Z' : σ → IntRandomVariable} {p : ℝ}
    (hDataZ : FamilyDisagreementBound Z Z' p) (α γ : σ) (b c : ℤ) : FamilyDisagreementBound
        (updateLinearCombination Z α γ b c) (updateLinearCombination Z' α
             γ b c) p := by
  have := Fintype.ofFinite σ
  convert coupled_map Z Z' p hDataZ (fun x v => if x = α then b * v α + c * v γ else v x) using 1 <;>
    funext x ω <;> by_cases hx : x = α <;> simp [updateLinearCombination, hx]

private theorem renameFamily_inv_self {σ : Type} (g : finiteRenamingGroup) (Z : σ → IntRandomVariable) : renameFamily g⁻¹ (renameFamily g
    Z) = Z :=
  funext fun α => PrimeCoordinates.RenamingInvariance.rename_inv_rename g (Z α)

private theorem exists_unique_signedDigit_of_dep_one {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ β₀ : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β₀ = l ∧ G.SignedDigitExpansion.depth3 β₀ = 0 ∧
        ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = β₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj0 : j = 0 := by change j < dep l' at hj; omega
  subst hj0
  rfl

private theorem rowComb_survives_zero_slot {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : IsPlaneNorm dep → IntRandomVariable)
    (z : ι → ℤ) (l : ι) (β₀ : SignedDigitExpansion dep) (hl : G.SignedDigitExpansion.slot β₀ = l)
    (huniq : ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = β₀) :
    updateLinearCombination (G.survives dep z F) (β₀, false) (β₀, true) 1 (-z l) =
      G.survives dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [updateLinearCombination, G.survives]
  | false =>
    by_cases hβ : β = β₀
    · subst hβ
      simp [updateLinearCombination, G.survives, hl]
    · have hSlotNe : G.SignedDigitExpansion.slot β ≠ l := fun h => hβ (huniq β h)
      simp [updateLinearCombination, G.survives, hβ, hSlotNe]

namespace PrimeFrame.StageRepresentatives
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeFrame K dep τ}
  (V : a.StageRepresentatives)

theorem localRelSum_le_log_mul_rel (h : K.ScaleHypotheses2) (hs : DepthWeightBounds K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : SignedDigitExpansion dep → ℝ≥0) (hz : a.IsBounded2 z) (hl : dep l = 1) (hZPos5 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (hGLeQ : g ≤ K.Q)
    (hSlotIndicator : ∀ β, s β = if G.SignedDigitExpansion.slot β = l then 1 else 0) :
    LatticeReductionBounds.shiftedRelation A u (g * K.levelScale) (V.stageSubobject ⟨z, s, 0, b⟩) (V.stageSubobject ⟨0, s, 0, b
        - g⟩) ≤
      3 * K.levelLambdaDivPow 2 * K.J := by
  have hN := h.numerical_bounds
  obtain ⟨β₀, hBetaMem2, hBetaLe4, hBetaSpec2⟩ := exists_unique_signedDigit_of_dep_one hl
  have hSIndicator : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [hSlotIndicator, hBetaMem2]
    · have hSlotNe : G.SignedDigitExpansion.slot β ≠ l := fun h' => hβ (hBetaSpec2 β h')
      simp [hSlotIndicator, hβ, hSlotNe]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : SignedDigitExpansion dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [hSIndicator]; split_ifs <;> simp, by simp⟩
  have hw : admissibleWeights s 0 := ⟨hst, β₀, Or.inl (by simp [hSIndicator])⟩
  obtain ⟨hSRep, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have hTails : InterlacingTails (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert stepProfile_succ_interlacingTails hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, depthWeight, hBetaLe4, hSIndicator]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (gramNorm_and_sum_scaledWt_le hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.q_pow_mono (by norm_num)
    nlinarith [hN.hundred_le_q_real]
  have hFrame := box_law_rename a.frame a.offset7 0 a.hCoordFamily (a.move z)
  have hKRel : K.ShearConditions (renameFamily (a.move z) a.frame) a.offset7 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { hCoordFamily := hFrame
      hundred_le_lam := fun δ => (a.size δ).2
      card := (card_indexTypes_le_pow hN hs).2.2
      ne := by simp
      importedHeightGapProof := a.importedHeightGapProof β₀
      hCardBound4 := hSRep.smul hN _ (V.isFinite s 0)
      rep := hrep.smul hN _ a.hCoordFamily.1
      interlacingTails := hTails
      sum_le := hsum }
  obtain ⟨f, hF0, hcon⟩ := h.params_height_approx_spec _ _ _ _ _ _ hKRel
  have hZLe : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.exponent2 l = Real.exp (a.exponent2 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.tauBound l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.j_pos.le (hN.one_le_q_pow_real 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.exponent2 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.exponent2 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hZPos5.le⟩
  have hS0Pos : 0 < s₀ := by omega
  have hDvd : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have hS0Le : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have hLogULe : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hS0Pos hDvd
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos hDvd hS0Pos)]
    linarith
  have hkPos : 0 < K.k := by have := hN.nodes.1; omega
  have hKPosReal : (0 : ℝ) < K.k := by exact_mod_cast hkPos
  obtain ⟨hC₁, hC₂, hCThird, -⟩ := hN.ceil_scaled_lambda_four_bounds
  have hφ : 0 ≤ g * K.levelScale := mul_nonneg hg hN.level_scale_pos.le
  have hOneLeW4 : 1 ≤ K.levelLambdaDivPow 4 := hN.one_le_scaled_lambda (by norm_num)
  have hKWLe : (K.k : ℝ) * (2 * K.levelLambdaDivPow 60) ≤ K.k * K.levelLambdaDivPow 52 := by
    have := hN.hundred_mul_scaled_lambda_le (i := 52) (j := 60) (by norm_num)
    have := hN.scaled_lambda_pos 60
    gcongr
    linarith
  have hKWLeFifty : (K.k : ℝ) * (2 * K.levelLambdaDivPow 60) ≤ K.k * K.levelLambdaDivPow 50 :=
    hKWLe.trans (by gcongr; exact hN.scaled_lambda_antitone (by norm_num))
  have hTwoLeQPow : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_mul_q_pow_le_nat (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have hHundredLeQPow : 100 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_q_pow_le_nat (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, hCSpec⟩ := hcon s₀ u ⌈g * K.levelScale⌉₊ (K.k * ⌈K.levelLambdaDivPow 4⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.levelLambdaDivPow 4⌉₊ : ℕ)) hS0Pos hDvd (Nat.mul_pos hkPos hCThird)
  have hCLower : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.levelLambdaDivPow 4⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.levelLambdaDivPow 4⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have hCUpper : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have hLevelUpper : (V.level s 0 b : ℝ) - ⌈K.levelLambdaDivPow 4⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ hKPosReal]
    linarith
  have hLevelLower : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ hKPosReal]
    linarith
  have hw₁ := V.levelBounds s 0 b
  have hw₂ := V.levelBounds s 0 (b - g)
  have hG₁ : g * K.levelScale ≤ ⌈g * K.levelScale⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.levelScale⌉₊ : ℝ) < g * K.levelScale + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 2 * K.levelLambdaDivPow 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hCastEq : ((c - ⌈g * K.levelScale⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.levelScale⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.levelScale⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      5 * K.levelLambdaDivPow 4 := by
    rw [hCastEq, sub_div, mul_div_cancel_right₀ _ hKPosReal.ne', abs_le]
    constructor <;> linarith
  have hf₀ := hF0 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, rowComb_one_zero] at hf₀
  have hSurvives : K.representsWeights (G.survives dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * K.levelLambdaDivPow 52) 90 2 :=
    (hf₀.change_frame (i := 97) hN (a.move_agreeOff_digit_image z hz)).mono hN hKWLe (by norm_num) le_rfl
  have hSmul := hf₀.smul hN (a.move z)⁻¹ hFrame.1
  rw [renameFamily_inv_self] at hSmul
  have hHL := a.weighted_mass_sub_error_le_degree hN hs K.k s 0 _ hkPos hst (hSmul.mono hN hKWLeFifty (by norm_num) hTwoLeQPow)
  rw [ScaleParameters.degree_rename _ hf₀.1.1] at hHL
  rw [ScaleParameters.degree_rename _ (V.isFinite s 0)] at hCSpec
  have hStep := (hF0 s₀ hS0Le).change_frame (i := 97) hN (rowComb_preserves_close (a.move_agreeOff_digit_image z hz) _ _ 1 _)
  rw [hs₀, rowComb_survives_zero_slot a.frame z l β₀ hBetaMem2 hBetaSpec2] at hStep
  have hSOrZero : ∀ β, s β ≤ (0 : SignedDigitExpansion dep → ℝ≥0) β ∨ Function.update z l 0 (G.SignedDigitExpansion.slot β) = 0 := by
    intro β
    by_cases hβ : G.SignedDigitExpansion.slot β = l
    · right
      simp [hβ]
    · left
      simp [hSlotIndicator, hβ]
  have hSurvivesZero : K.representsWeights (G.survives dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * K.levelLambdaDivPow 52) 90 2 := by
    rw [ScaleParameters.approxFiltration_survives_iff a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [ScaleParameters.approxFiltration_survives_iff a.frame (Function.update z l 0) s 0 _ _ _ _ _ hSOrZero] at hStep
    exact hStep.mono hN hKWLe (by norm_num) le_rfl
  have ts₁ := a.step_approx_target_model hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (2 * K.levelLambdaDivPow 4) hkPos hw
    hSurvives hd₁
  have ts₂ := a.step_approx_target_model hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.levelScale⌉₊ * K.k)
    (V.level s 0 (b - g)) (5 * K.levelLambdaDivPow 4) hkPos hw hSurvivesZero hd₂
  rw [hCastEq] at ts₂
  have hZeroBound : a.IsBounded2 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hRelZ := (stage_approximation_bounds hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have hRelZero := (stage_approximation_bounds hN hs V ⟨0, s, 0, b - g⟩ ⟨hZeroBound, hw⟩).1
  have dA := hRelZ.dist_le_of_common_approximation hN hs ts₁ (by omega)
  have hTs := ts₂.dist_le_of_common_approximation hN hs hRelZero (by omega)
  have hmid : LatticeReductionBounds.shiftedRelation A u ⌈g * K.levelScale⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k)) ≤ 5 * K.levelLambdaDivPow 5 * K.J := by
    have hX := (LatticeReductionBounds.shifted_relation_range A u (⌈g * K.levelScale⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have hOneLeProdK : (1 : ℝ) ≤ K.k * K.levelLambdaDivPow 9 * K.lambdaScale :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hkPos)
        (hN.one_le_scaled_lambda (by norm_num))) hN.one_le_lambda
    have hIndexJ := le_mul_of_one_le_left hN.j_pos.le hOneLeProdK
    have hKMulLe : (K.k : ℝ) * (K.levelLambdaDivPow 60 * K.lambdaScale * K.J) ≤
        K.k * (K.levelLambdaDivPow 9 * K.lambdaScale * K.J) := by
      have := hN.scaled_lambda_antitone (i := 9) (j := 60) (by norm_num)
      have := hN.lambda_pos
      have := hN.j_pos
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hKPosReal.le) hX
    have hB := mul_le_mul_of_nonneg_left hD hKPosReal.le
    have e : (K.k : ℝ) * K.levelLambdaDivPow 4 * (5 * K.levelLambdaDivPow 5 * K.J) =
        5 * (K.k * K.levelLambdaDivPow 9 * K.lambdaScale * K.J) := by
      linear_combination (5 * K.k * K.J) * K.scaled_lambda_mul 4 5
    push_cast at hCSpec
    refine le_of_mul_le_mul_left ?_ (mul_pos hKPosReal (hN.scaled_lambda_pos 4))
    linarith
  have hmono := (LocalDegreeBounds.shifted_relation_bounds A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have hσ : K.levelScale ≤ K.lambdaScale := by
    linarith [hN.level_scale_bounds.2, hN.lambda_pos]
  have hGMulLe : g * K.levelScale ≤ K.Q * K.lambdaScale :=
    mul_le_mul hGLeQ hσ hN.level_scale_pos.le hN.qpow_pos.le
  have hQPowBound2 := hN.hundred_mul_div_q_pow_le zero_le_one (i := 4) (j := 32) (by norm_num)
  have hQPowBound := hN.hundred_mul_div_q_pow_le zero_le_one (i := 4) (j := 60) (by norm_num)
  have hNNe := hN.lambda_pos.ne'
  have hq4 := (hN.q_pow_pos 4).ne'
  have hr₁ : 2 * (2 * K.levelLambdaDivPow 4) / K.lambdaScale = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ScaleParameters.scaled_lambda_eq_div_pow]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.levelLambdaDivPow 4) / K.lambdaScale = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ScaleParameters.scaled_lambda_eq_div_pow]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at hTs
  have hRelNonneg := ValuedLattice.rel_nonneg ((f 0).step c) (V.stageSubobject ⟨z, s, 0, b⟩)
  have hRelNonnegZero := ValuedLattice.rel_nonneg (V.stageSubobject ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k))
  rw [ValuedLattice.valDist_eq_rel_add_rel] at dA hTs
  have hrel : ValuedLattice.rel (V.stageSubobject ⟨z, s, 0, b⟩) ((f 0).step c) +
      ValuedLattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k))
        (V.stageSubobject ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.q_pow_pos 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hLogMulRel : Real.log u * (g * K.levelScale) * (ValuedLattice.rel (V.stageSubobject ⟨z, s, 0, b⟩)
      ((f 0).step c) + ValuedLattice.rel ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k))
        (V.stageSubobject ⟨0, s, 0, b - g⟩)) ≤ 90 * K.levelLambdaDivPow 3 * K.J := by
    have hIndexJ := hN.j_pos
    have h₁ : Real.log u * (g * K.levelScale) ≤ 3 * K.J * (K.Q * K.lambdaScale) :=
      mul_le_mul hLogULe hGMulLe hφ (by linarith)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _))
      (by have := hN.qpow_pos; have := hN.lambda_pos; positivity)
    have e : 3 * K.J * (K.Q * K.lambdaScale) * (30 * (1 / (K.Q : ℝ) ^ 4)) =
        90 * K.levelLambdaDivPow 3 * K.J := by
      have := hN.qpow_pos.ne'
      rw [ScaleParameters.scaled_lambda_eq_div_pow]
      field_simp
      ring
    linarith
  have hfin : 90 * K.levelLambdaDivPow 3 * K.J + 5 * K.levelLambdaDivPow 5 * K.J ≤ 3 * K.levelLambdaDivPow 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.hundred_mul_scaled_lambda_le (i := 2) (j := 3) (by norm_num)) hN.j_pos.le
    have h₂ := mul_le_mul_of_nonneg_right
      (hN.hundred_mul_scaled_lambda_le (i := 2) (j := 5) (by norm_num)) hN.j_pos.le
    have h₃ := mul_pos (hN.scaled_lambda_pos 2) hN.j_pos
    linarith
  have t₁ := LatticeReductionBounds.shifted_relation_triangle A u _ (V.stageSubobject ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.stageSubobject ⟨0, s, 0, b - g⟩) hφ
  have t₂ := LatticeReductionBounds.shifted_relation_triangle A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ * K.k)) (V.stageSubobject ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (LatticeReductionBounds.shifted_relation_range A u _ (V.stageSubobject ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (LatticeReductionBounds.shifted_relation_range A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.levelScale⌉₊ *
      K.k))
    (V.stageSubobject ⟨0, s, 0, b - g⟩) hφ).2
  linarith

end PrimeFrame.StageRepresentatives

end ArithBounds.InfiniteDepthScaling
