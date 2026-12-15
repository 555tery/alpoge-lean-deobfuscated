/- Reading edition
Combines the boundary normal crossing property, coordinate and height identities, and a
discriminant monotonicity hypothesis to derive the main statement for the three-point
projective line.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module SmoothProjModel

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

theorem boundary_normal_crossing (hWeight3 : ProjectiveLineRegularStalks) (hReductionInput6 : BoundaryLocalParameters) :
    IsStrictNormalCrossingsDivisor boundaryIdeal :=
  fun y => ⟨hWeight3 y, hReductionInput6 y⟩

private theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.logarithmicRadical2 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem log_abs_discr_nonneg22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem projective_line_main_of_hypotheses (hData11 : IsStrictNormalCrossingsDivisor boundaryIdeal)
    (hRatCase : ∀ i,
      projectiveLineModel.IsSaturatedForm boundaryIdeal 0 (lineForms i))
    (hCount4 : TruncatedCountLeRadical) (hAssume : AffinePointOverSimpleExtension) (auxiliary_properties : LineCoordinatesAndFormsEvaluation)
    (incidentLineFiber : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : projectiveLineModel.RationalPoint2 F)
      (s : projectiveLineModel.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ projectiveLineModel.K s = lineParameter →
      P.iso ((projectiveLineModel.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ boundaryIdeal.support)
    (hRoot : ClosedSubsetPolynomialVanishing) (hBetaPowLe2 : LogHeightOnePairEqAffine) (hExpansionInput : RadicalDiscriminantExtensionBound) :
    UniformAbcOfSchemeHeight := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have hOneAddEpsPos : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε hOneAddEpsPos
  have hEpsPrimeLeOne : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, hDataZ, hB⟩ :=
    hV ℚ projectiveLineModel boundaryIdeal hData11 0 1 lineForms hRatCase d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z hDataZ
  refine ⟨max ((1 + ε) * C) (ArithmeticResults.coefficientHeightSum f + Real.log 2), ?_⟩
  intro F _ _ hdeg x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := hAssume F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with hXiDef
  have hξ : algebraMap L F ξ = x := rfl
  have hXiNeZero : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have hXi4 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have hHeight : StatementData.ht x = StatementData.ht ξ := by rw [← hξ]; exact ArithmeticResults.height_algebraMap_eq ξ
  have hnn : 0 ≤ StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (logarithmic_radical_nonneg x) (div_nonneg (log_abs_discr_nonneg22 F) (Nat.cast_nonneg _))
  have hMainBound : StatementData.ht x ≤ (1 + ε) * (StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (ArithmeticResults.coefficientHeightSum f + Real.log 2) := by
    by_cases hPCast : P.pt ∈ Z
    · have hr := hf L P s hs hPCast
      rw [hPx] at hr
      have hb := ArithmeticResults.height_root_le_poly_height_add_log_two (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (ArithmeticResults.coefficientHeightSum f + Real.log 2)
      nlinarith
    · have hPD := incidentLineFiber L P s ξ hs hPx hXiNeZero hXi4
      obtain ⟨hy, hz⟩ := auxiliary_properties L P s ξ hs hPx
      have hDegreeBound : finrank ℚ L ≤ d := by
        rw [← hdeg]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L hDegreeBound P hPCast hPD ![1, ξ] ![1, ξ] hy hz
      have hc := hCount4 L ξ hXiNeZero hXi4
      have ht := hExpansionInput L F ξ hXiNeZero hXi4
      rw [hξ, hdeg] at ht
      simp only [discr_rat] at key
      have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have hHeightDef : StatementData.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (projectiveLineModel.M + 1) → L) /
          (finrank ℚ L : ℝ) = StatementData.ht ξ := by
        rw [hHeightDef]
        exact congrArg (· / (finrank ℚ L : ℝ)) (hBetaPowLe2 L ξ)
      have hHReal : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          StatementData.ht ξ := by
        rw [hHeightDef]
        exact congrArg (· / (finrank ℚ L : ℝ)) (hBetaPowLe2 L ξ)
      rw [hH, hHReal] at key
      have h2 : (1 - ε') * StatementData.ht ξ ≤ StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [hEpsPrimeLeOne] at h2
      have h3 : StatementData.ht ξ ≤ (1 + ε) * (StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hOneAddEpsPos] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (ArithmeticResults.coefficientHeightSum f + Real.log 2)
      nlinarith
  exact hMainBound

theorem main_of_projective_line_statements (s₁ : ChartSectionsPolynomial) (s₂ : RegularStalksOfChartSections)
    (s₃ : BoundaryRadicalOfChartSections) (s₄ : BoundaryEquationsOfRadical)
    (s₅ : BoundaryParametersOfChartEquations) (s₆ : LineLogFormsOfBoundaryEquations)
    (s₇ : StalkVanishingOfBoundaryEquations) (s₈ : CountBoundOfStalkVanishing)
    (hInitialStep2 : AffinePointOfChartSections) (hIntermediateStep4 : LineCoordinatesAndFormsEvaluation) (hExpandStep : AvoidBoundaryOfChartEquations)
    (s₁₂ : ClosedSubsetPolyOfChartSections) (hPenultimateStep : LogHeightOnePairEqAffine) (hFinalStep5 : RadicalDiscriminantExtensionBound) :
    UniformAbcOfSchemeHeight :=
  have hExpandEq : BoundaryIdealChartEquations := s₄ (s₃ s₁)
  projective_line_main_of_hypotheses (boundary_normal_crossing (s₂ s₁) (s₅ s₁ hExpandEq)) (s₆ hExpandEq)
    (s₈ (s₇ hExpandEq)) (hInitialStep2 s₁) hIntermediateStep4 (hExpandStep hExpandEq) (s₁₂ s₁) hPenultimateStep hFinalStep5

end ArithmeticCore.V.SchemeSetting2
