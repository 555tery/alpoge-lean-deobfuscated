/- Reading edition
Establishes the norm-balancing multiplier reduction with a constant 2d² + 2d, using the
identity that infinite-place multiplicities sum to the field degree.
-/

module
public import P.Arithmetic.A.AuxiliaryArithmeticPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

private lemma sum_mult_eq_finrank (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem norm_balancing_multiplier_reduction_holds : NormBalancingMultiplierReduction := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD hDT => ?_⟩
  obtain ⟨hLD, hx⟩ := hL F
  have hBasicBound : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hMult : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [sum_mult_eq_finrank, hd]
  have hD0 : 0 ≤ logHouse D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans hDT
  have hNormComparison : integerLogHeight (Algebra.norm ℤ D) ≤ d * logHouse D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have hD3 := (hx D D).2.2.2.2.2.2.2.1 hD
  have hCardLe : (d : ℝ) * logHouse D ≤ d * T := mul_le_mul_of_nonneg_left hDT (by linarith)
  obtain ⟨ζ, -, hζ, hZetaAux12⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMult, ← hD3]
    linarith)
  rw [hd] at hZetaAux12
  set E : ℝ := 2 * d * onePlusLogAbsDiscriminant F with hE
  have hZetaSpec8 : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (hZetaAux12 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hZetaSpec8).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have hDNeZero : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have hLogHouseMul : logHouse (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hDNeZero)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have hNormLower5 : d * (T - E) ≤ integerLogHeight (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 hDNeZero, ← hMult, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have hLogHouseZeta : logHouse ζ ≤ logHouse (ζ * D) + ((d : ℝ) - 1) * logHouse D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have hDLeMul : ((d : ℝ) - 1) * logHouse D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left hDT (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * onePlusLogAbsDiscriminant F := by positivity
  have hdl : 0 ≤ (d : ℝ) * onePlusLogAbsDiscriminant F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
