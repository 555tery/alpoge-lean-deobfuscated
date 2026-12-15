/- Reading edition
Defines a complex linear functional on smooth functions over the Siegel chart by
integrating against exponential characters over a compact torus box, after proving the
torus parametrization lands in the chart and the integrand is continuous.
-/

module
public import P.AbelianHeights.A.AdmissibleThetaFourierExpansions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def diagImagShift (g : ℕ) (p : SymmetricIndex g) : ℝ := if p.1.1 = p.1.2 then 1 / 2 else 0

def torusChartPoint (v : ℝ × (SymmetricIndex g → ℝ)) : ExtendedSymmetricIndex g → ℂ :=
  fun t => t.elim (exp (v.1 * I)) fun p => v.2 p + diagImagShift g p * I

theorem torusChartPoint_mem (v : ℝ × (SymmetricIndex g → ℝ)) : torusChartPoint v ∈ siegelChartOpen g := by
  change sourceSiegel (symmetricMatrixOfCoords fun p => torusChartPoint v (some p))
  refine ⟨symmetricMatrixOfCoords_isSymm _, ?_⟩
  have h1 : (symmetricMatrixOfCoords fun p => torusChartPoint v (some p)).map Complex.im = 1 := by
    ext i j
    rw [Matrix.map_apply, symmetricMatrixOfCoords_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [torusChartPoint, diagImagShift, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne]
    · simp only [le_refl, dite_true, torusChartPoint, diagImagShift, Option.elim, ite_true, Matrix.one_apply_eq]
      simp
      norm_num
    · simp [torusChartPoint, diagImagShift, h.le, not_le.2 h, h.ne, Matrix.one_apply_ne h.ne']
  rw [h1]
  exact PosDef.one

def fourierIntegrand (M d : ℕ) (m : SymmetricIndex g → ℤ) (F : SiegelChartAlgebra g) (v : ℝ × (SymmetricIndex g → ℝ)) : ℂ :=
  holomorphicAlgebra.extend2 F (torusChartPoint v) * exp (-(d * v.1 * I)) *
    exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + diagImagShift g p * I) / (M : ℂ) ^ 2))

private theorem continuous_fourierIntegrand (M d : ℕ) (m : SymmetricIndex g → ℤ) (F : SiegelChartAlgebra g) :
    Continuous (fourierIntegrand M d m F) := by
  have hP : Continuous (torusChartPoint (g := g)) := by
    refine continuous_pi fun t => ?_
    cases t with
    | none => exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
    | some p => exact (Complex.continuous_ofReal.comp ((continuous_apply p).comp continuous_snd)).add continuous_const
  have hE : Continuous fun v => holomorphicAlgebra.extend2 F (torusChartPoint v) :=
    (holomorphicAlgebra.cont_diff_on_extend F).continuousOn.comp_continuous hP torusChartPoint_mem
  unfold fourierIntegrand
  fun_prop

private theorem fourierIntegrand_add (M d : ℕ) (m : SymmetricIndex g → ℤ) (F G : SiegelChartAlgebra g) (v) :
    fourierIntegrand M d m (F + G) v = fourierIntegrand M d m F v + fourierIntegrand M d m G v := by
  have h := holomorphicAlgebra.extend_apply2 (F + G) ⟨torusChartPoint v, torusChartPoint_mem v⟩
  simp only [fourierIntegrand, h, holomorphicAlgebra.extend_apply2 F ⟨torusChartPoint v, torusChartPoint_mem v⟩,
    holomorphicAlgebra.extend_apply2 G ⟨torusChartPoint v, torusChartPoint_mem v⟩]
  change ((F : siegelChartOpen g → ℂ) _ + (G : siegelChartOpen g → ℂ) _) * _ * _ = _
  ring

private theorem fourierIntegrand_smul (M d : ℕ) (m : SymmetricIndex g → ℤ) (c : ℂ) (F : SiegelChartAlgebra g) (v) :
    fourierIntegrand M d m (c • F) v = c * fourierIntegrand M d m F v := by
  have h := holomorphicAlgebra.extend_apply2 (c • F) ⟨torusChartPoint v, torusChartPoint_mem v⟩
  simp only [fourierIntegrand, h, holomorphicAlgebra.extend_apply2 F ⟨torusChartPoint v, torusChartPoint_mem v⟩]
  change (c * (F : siegelChartOpen g → ℂ) _) * _ * _ = _
  ring

def fourierCoeffFunctional (M d : ℕ) (m : SymmetricIndex g → ℤ) : SiegelChartAlgebra g →ₗ[ℂ] ℂ where
  toFun F := ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (SymmetricIndex g)) : ℝ) : ℂ)⁻¹ *
    ∫ v in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : SymmetricIndex g → ℝ) (fun _ => (M : ℝ) ^ 2),
      fourierIntegrand M d m F v
  map_add' F G := by
    have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : SymmetricIndex g → ℝ) (fun _ => (M : ℝ) ^ 2)) :=
      isCompact_Icc.prod isCompact_Icc
    simp only [fourierIntegrand_add]
    rw [MeasureTheory.integral_add ((continuous_fourierIntegrand M d m F).continuousOn.integrableOn_compact hK)
      ((continuous_fourierIntegrand M d m G).continuousOn.integrableOn_compact hK), mul_add]
  map_smul' c F := by
    simp only [fourierIntegrand_smul, MeasureTheory.integral_const_mul, RingHom.id_apply, smul_eq_mul]
    ring

end ArithmeticCore.AbelianHeights2
