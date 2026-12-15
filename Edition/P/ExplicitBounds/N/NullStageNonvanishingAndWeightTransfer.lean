/- Reading edition
Extracts an earlier stage with nonzero evaluation from the recursive null submodule and
establishes evaluation compatibility and weight bounds for enlarged coordinates.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.W.WittAdditionPullbackVariables

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem null_succ_eq_sup_stage2 (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U (j + 1) = null p
        (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j ⊔ PrimeDefectBounds.nullStage p n k r τ γ U j :=
  rfl

theorem exists_nonvanishing_stage_of_null (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n) (w : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n), F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j →
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ PrimeDefectBounds.nullStage p n k r τ γ U i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNonzero => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNonzero (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNonzero => by
    rw [null_succ_eq_sup_stage2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hEvalBZero : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNonzero (by rw [map_add, h, hEvalBZero, add_zero])
      obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_nonvanishing_stage_of_null p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hGSpec⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hEvalBZero⟩

theorem eval_rename_of_modEq (p : ℕ) [Fact p.Prime] (y : PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (PrimeDefectBounds.defectDepth ι κ φ n s) (integerWittPoint p
        (PrimeCoordinates.PrimeFieldClosure p) y)
        (PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F := by
  unfold PrimeDefectBounds.embedBase ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_integer_family_of_mod_eq (p := p) (S := PrimeCoordinates.PrimeFieldClosure p) (ι :=
      Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact AdditionPullback.truncate_eq_iff_coeff.1 ht v.1.2 v.2

end chain

section constants
private theorem stage_scale_nonneg (k s j : ℕ) : 0 ≤ PrimeDefectBounds.stageScale k s j := by
  unfold PrimeDefectBounds.stageScale PrimeDefectBounds.degreeFactor PrimeDefectBounds.errorScale
  split_ifs
  · exact le_rfl
  · positivity

theorem theta_le_stageMargin {k s : ℕ} (hθ : 0 < PrimeDefectBounds.baseMargin k s) (j : ℕ) : PrimeDefectBounds.baseMargin k s ≤
    PrimeDefectBounds.stageMargin k s j := by
  unfold PrimeDefectBounds.stageMargin
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem theta_le_tailThreshold (k s j : ℕ) : PrimeDefectBounds.baseMargin k s ≤ PrimeDefectBounds.tailBudget k s j := by
  unfold PrimeDefectBounds.tailBudget
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => stage_scale_nonneg k s i))
  unfold PrimeDefectBounds.degreeFactor; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem weightBelow_to_indicator_and_unit {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoordPolynomial K dep} (hR : R ∈ weightBelow p dep K 1
        (θ * N)) :
    R ∈ weightAtMost p dep K (indicatorWeight2 T) (μ * N) ∧ R ∈ weightAtMost p dep K 1 (μ * N) := by
  have hThetaMulLe : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_weightAtMost_iff]
    intro a ha
    have h1 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
      indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith [(mem_weight_lt_iff.1 hR) a ha]
  · rw [mem_weightAtMost_iff]
    intro a ha
    linarith [(mem_weight_lt_iff.1 hR) a ha]
end count

end ArithBounds.DiscreteRules
