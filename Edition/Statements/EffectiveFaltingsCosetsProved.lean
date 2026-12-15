/- Reading edition
The proof translates abelian varieties, coordinate charts, logarithmic forms and group
laws between the public and imported formulations, then identifies the constants defining
the effective Vojta bound. These equivalences transfer the explicit height estimates,
Ackermann bounds and degree bounds for exceptional cosets to the public statement.
-/

import Statements.EffectiveFaltingsCosets
import P.AdditionalResults.D.DegreeBoundedExceptionalCosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace WeightCut

theorem definitions_eq :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.AbelianSetting2.Algebraic2 ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.AbelianSetting2.Ground2 ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.AbelianSetting2.specMap2 ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.AbelianSetting2.value2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.ArithmeticCore.V.Vojta.jump2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.ArithmeticCore.Specialization16.IsTangentData ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.ArithmeticResults.GeneratedCotangent2.specialise2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.ArithmeticResults.LogCotangent2.Homogeneous2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.ArithmeticResults.LogCotangent2.Interior2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.ArithmeticResults.LogCotangent2.logValue2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.ArithmeticResults.LogCotangent2.Sized2 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.ArithmeticResults.LogCotangent2.coeffHeight2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev upAbelianVariety {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting2.AbelianVariety2 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev ofImportedAbelianVariety {K : Type} [Field K] (A : _root_.AbelianSetting2.AbelianVariety2 K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev toImportedCharts2 {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting2.AbelianVariety2.importedCharts (K := K) (upAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev upCharts {K : _root_.AbelianSetting2.Ground2} {A : _root_.AbelianSetting2.AbelianVariety2 K} {m : ℕ}
    (c : A.importedCharts m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (ofImportedAbelianVariety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self2, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev toImportedLogForms {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.ArithmeticResults.LogCotangent2.importedLogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev toImportedGroupLaw {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.ArithmeticResults.LogCotangent2.importedLogForms.importedGroupLaw (toImportedLogForms ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev ofImportedLogForms {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.ArithmeticResults.LogCotangent2.importedLogForms ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.linearRelation2, ω.glue⟩

abbrev ofImportedGroupLaw {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.ArithmeticResults.LogCotangent2.importedLogForms ρ} (G : ω.importedGroupLaw) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (ofImportedLogForms ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem additionLawsExistIff :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting2.importedAdditionLawsExist := by
  constructor
  · intro h K one_le_I_two A r c
    exact @h K one_le_I_two (ofImportedAbelianVariety A) r (upCharts c)
  · intro h K one_le_I_two A r c
    exact @h K one_le_I_two (upAbelianVariety A) r (toImportedCharts2 c)

theorem offCosetsWithIff (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting2.importedOffCosetsWith a B := by
  constructor
  · intro h g K one_le_I_two A r c
    exact @h g K one_le_I_two (ofImportedAbelianVariety A) r (upCharts c)
  · intro h g K one_le_I_two A r c
    exact @h g K one_le_I_two (upAbelianVariety A) r (toImportedCharts2 c)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem off_cosets_with_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.AbelianSetting2.importedOffCosetsWith a (growthValue a) :=
  WeightCut.offCosetsWithIff a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.ArithmeticResults.LogCotangent2.importedCosetsUniform a B := by
  constructor
  · intro h g k one_le_I_two alpha_add_three_le_two_pow_I_two r ι ι' one_le_second_constant scaled_second_constant_le_aux ρ hρ ω G
    exact @h g k one_le_I_two alpha_add_three_le_two_pow_I_two r ι ι' one_le_second_constant scaled_second_constant_le_aux ρ hρ (ofImportedLogForms ω) (ofImportedGroupLaw G)
  · intro h g k one_le_I_two alpha_add_three_le_two_pow_I_two r ι ι' one_le_second_constant scaled_second_constant_le_aux ρ hρ ω G
    exact @h g k one_le_I_two alpha_add_three_le_two_pow_I_two r ι ι' one_le_second_constant scaled_second_constant_le_aux ρ hρ (toImportedLogForms ω) (toImportedGroupLaw G)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem cosets_uniform_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.ArithmeticResults.LogCotangent2.importedCosetsUniform a (growthValue a) :=
  WeightCut.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.ArithmeticResults.LogCotangent2.importedCosetListWith a B := by
  constructor
  · intro h g k one_le_I_two alpha_add_three_le_two_pow_I_two θ r ι ι' one_le_second_constant ρ hρ ω G
    exact @h g k one_le_I_two alpha_add_three_le_two_pow_I_two θ r ι ι' one_le_second_constant ρ hρ (ofImportedLogForms ω) (ofImportedGroupLaw G)
  · intro h g k one_le_I_two alpha_add_three_le_two_pow_I_two θ r ι ι' one_le_second_constant ρ hρ ω G
    exact @h g k one_le_I_two alpha_add_three_le_two_pow_I_two θ r ι ι' one_le_second_constant ρ hρ (toImportedLogForms ω) (toImportedGroupLaw G)

open ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2 ArithmeticCore.Effective.LogCotangent2 in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.ArithmeticResults.LogCotangent2.importedCosetListWith a (growthValue a) :=
  WeightCut.list a _

theorem constant_size_c_eq : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.ArithmeticCore.ConstantTuple2.importedConstantSizeC := rfl

theorem comparison_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstant := rfl

theorem comparison_constant_diagonal_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstantDiagonal := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.ArithmeticCore.E.UniformDimensionBounds.importedComparisonConstantDiagonal
  rw [comparison_constant_eq]

theorem auxiliary_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.ArithmeticCore.E.importedAuxiliaryConstant := rfl

theorem constant_m_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.ArithmeticCore.E.importedConstantM := rfl

theorem constant_c_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.ArithmeticCore.E.importedConstantC := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.ArithmeticCore.E.importedConstantC
  rw [constant_size_c_eq]

theorem constant_h_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.ArithmeticCore.E.constantH2 := rfl

theorem derivative_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.ArithmeticCore.E.importedDerivativeConstant := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.ArithmeticCore.E.importedDerivativeConstant
  rw [constant_h_eq, constant_c_eq, constant_m_eq]

theorem constant_zero_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.ArithmeticCore.E.importedConstantZero := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.ArithmeticCore.E.importedConstantZero
  rw [derivative_constant_eq, comparison_constant_diagonal_eq, auxiliary_constant_eq]

theorem primitive_element_constant_eq : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.ArithmeticCore.importedPrimitiveElementConstant := rfl

theorem norm_form_constant_eq : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.ArithmeticCore.importedNormFormConstant := rfl

theorem c_rel_eq : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.ArithmeticCore.importedCRel := rfl

theorem block_size_eq : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.ArithmeticCore.importedBlockSize := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.ArithmeticCore.importedBlockSize
  rw [c_rel_eq, norm_form_constant_eq, primitive_element_constant_eq]

theorem jump_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.ArithmeticCore.V.Vojta.jump2 := rfl

theorem base_bound_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.ArithmeticCore.V.Vojta.importedBaseBound := rfl

theorem vojtaBoundAgrees : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.ArithmeticCore.V.Vojta.importedVojtaBound := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.ArithmeticCore.V.Vojta.importedVojtaBound
  rw [jump_eq, base_bound_eq]

theorem vojta_const_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst
  rw [vojtaBoundAgrees, constant_zero_eq, block_size_eq]

theorem explicitWithVojtaConstIff : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.ArithmeticCore.V.Vojta.jump2^[j] _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst)) ∧
      (type_of% @_root_.ArithmeticCore.VojtaJumpTower.importedIteratedJumpAckermannBound) ∧
      (type_of% @_root_.AbelianSetting2.importedAdditionLawsExistProof) ∧
      (type_of% @_root_.AbelianSetting2.importedExplicitOffCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitUniformCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitCosetListBound)) := by
  rw [vojta_const_eq]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [jump_eq, additionLawsExistIff, off_cosets_with_iff (_root_.ArithmeticCore.V.Vojta.jump2^[5] _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst),
    cosets_uniform_iff (_root_.ArithmeticCore.V.Vojta.jump2^[4] _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst), listSum (_root_.ArithmeticCore.V.Vojta.jump2^[6] _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst)]

theorem ackermannBoundsIff : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.AbelianSetting2.importedAckermannOffCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedAckermannCosetListBound)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [offCosetsWithIff, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.AbelianSetting2.importedOffCutCosetsWith a B e := by
  constructor
  · intro h g K one_le_I_two A r c
    exact @h g K one_le_I_two (ofImportedAbelianVariety A) r (upCharts c)
  · intro h g K one_le_I_two A r c
    exact @h g K one_le_I_two (upAbelianVariety A) r (toImportedCharts2 c)

theorem cutOutInWeightIff : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.AbelianSetting2.importedCutOutInWeightTheorem) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [WeightCut.cut]

theorem target_matches : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.ArithmeticCore.V.Vojta.jump2^[j] _root_.ArithmeticCore.EffectiveDiophantineBounds2.importedVojtaConst)) ∧
      (type_of% @_root_.ArithmeticCore.VojtaJumpTower.importedIteratedJumpAckermannBound) ∧
      (type_of% @_root_.AbelianSetting2.importedAdditionLawsExistProof) ∧
      (type_of% @_root_.AbelianSetting2.importedExplicitOffCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitUniformCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitCosetListBound)) ∧
      ((type_of% @_root_.AbelianSetting2.importedAckermannOffCosetsBound) ∧
      (type_of% @_root_.ArithmeticCore.Effective.LogCotangent2.importedAckermannCosetListBound)) ∧
      (type_of% @_root_.AbelianSetting2.importedCutOutInWeightTheorem)) :=
  and_congr explicitWithVojtaConstIff (and_congr ackermannBoundsIff cutOutInWeightIff)

theorem explicitVojtaCosetBounds : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  explicitWithVojtaConstIff.mpr ⟨fun j => (_root_.ArithmeticCore.Effective.LogCotangent2.importedIteratedJumpProperties j).1,
    @_root_.ArithmeticCore.VojtaJumpTower.importedIteratedJumpAckermannBound,
    @_root_.AbelianSetting2.importedAdditionLawsExistProof,
    @_root_.AbelianSetting2.importedExplicitOffCosetsBound,
    @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitUniformCosetsBound,
    @_root_.ArithmeticCore.Effective.LogCotangent2.importedExplicitCosetListBound⟩

theorem ackermannCosetBounds : EffectiveFaltingsCosets.AckermannBounds :=
  ackermannBoundsIff.mpr ⟨_root_.AbelianSetting2.importedAckermannOffCosetsBound, _root_.ArithmeticCore.Effective.LogCotangent2.importedAckermannCosetListBound⟩

theorem exceptionalCosetsCutOutInWeight : EffectiveFaltingsCosets.CutOutInWeight :=
  cutOutInWeightIff.mpr _root_.AbelianSetting2.importedCutOutInWeightTheorem

theorem published_result : EffectiveFaltingsCosets.Statement :=
  ⟨explicitVojtaCosetBounds, ackermannCosetBounds, exceptionalCosetsCutOutInWeight⟩

end WeightCut

end
