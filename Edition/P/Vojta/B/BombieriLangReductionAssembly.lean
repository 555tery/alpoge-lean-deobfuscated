/- Reading edition
Combines specialization obstructions, divisorial regularity, valuation covers and model
refinement to derive the stated Bombieri–Lang conclusion from the supplied hypotheses.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open StatementData

theorem model_forms_not_dense_of_conductor (hLocV : UnboundedSpecializationConductor) (hTRpow : TrdegOverRational)
    (hDerivationAux : RationalDerivationBasis) (hEAux : PluriFormEvaluation) (hLog : PairLogFormCriterion)
    (hOpenInter : NoSpecializationReduction) (hPointBounds2 : NoHomImpliesNotDense) : ModelFormsNotDense := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := hOpenInter hLocV hTRpow hDerivationAux hEAux hLog k V.functionField2 n Y hn hY F
  exact hPointBounds2 k V F A hA hE

theorem divisorial_regularity_of_height_one (hGSize : RegularImpliesNormal) (hGroupAux : HeightOneReduction)
    (hDiv : HeightOneDivisorial) (hApprox : LocalFormGenerator) (hRepresentation11 : FormsRegularUniv)
    (hWeight3 : DivisorialRegularityReduction) : DivisorialRegularity :=
  hWeight3 (hGroupAux hGSize) hDiv hApprox hRepresentation11

theorem is_regular_on_mono {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriForm2 k K n m} (hω : IsRegularOn2 k n m S ω) :
    IsRegularOn2 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem bombieri_lang_of_model_refinement (hFirstStep : ValuationCoverByAlgebras) (hMod : ModelExists)
    (hCBound : ModelRefinesCover) (hWeight3 : DivisorialRegularity) (hOn : ModelFormsNotDense) :
    ImportedBombieriLang := by
  intro k _ _ V n hn hG4 F _ _ _
  obtain ⟨hT, m, ω, hIndependence, hω⟩ := hG4
  obtain ⟨J, A, hA, hcov⟩ := hFirstStep k V.functionField2 n hT (hMod k V)
  obtain ⟨Y, hY⟩ := hCBound k V.functionField2 (hMod k V) J A (fun j => (hA j).1) hcov
  refine hOn k V n hn Y ⟨hT, m, ω, hIndependence, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact is_regular_on_mono hp (hWeight3 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem valuative_forms_not_dense_of_model (hMod : ModelExists) (hSelect : ModelRegularForms)
    (hOn : ModelFormsNotDense) : ValuativeFormsNotDense := by
  intro k _ _ V n hn hG4 F _ _ _
  obtain ⟨hT, m, ω, hIndependence, hω⟩ := hG4
  obtain ⟨Y, hY⟩ := hSelect k V.functionField2 n m (n + 1) ω (hMod k V) hω
  exact hOn k V n hn Y ⟨hT, m, ω, hIndependence, hY⟩ F

theorem bombieri_lang_of_reductions (hLocV : UnboundedSpecializationConductor) (hFirstStep : ValuationCoverByAlgebras)
    (hTRpow : TrdegOverRational) (hDerivationAux : RationalDerivationBasis) (hEAux : PluriFormEvaluation)
    (hLog : PairLogFormCriterion) (hOpenInter : NoSpecializationReduction) (hPointBounds2 : NoHomImpliesNotDense)
    (hMod : ModelExists) (hCBound : ModelRefinesCover) (hGSize : RegularImpliesNormal)
    (hGroupAux : HeightOneReduction) (hDiv : HeightOneDivisorial) (hApprox : LocalFormGenerator)
    (hRepresentation11 : FormsRegularUniv) (hWeight3 : DivisorialRegularityReduction) : ImportedBombieriLang :=
  bombieri_lang_of_model_refinement hFirstStep hMod hCBound
    (divisorial_regularity_of_height_one hGSize hGroupAux hDiv hApprox hRepresentation11 hWeight3)
    (model_forms_not_dense_of_conductor hLocV hTRpow hDerivationAux hEAux hLog hOpenInter hPointBounds2)

end ArithmeticCore.V.SchemeSetting2
