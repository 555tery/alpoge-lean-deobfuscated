/- Reading edition
The argument identifies the public and imported sets of possible conductor exponents by
matching Kodaira symbols in both directions. Equality of the resulting conductors and
explicit constants then transfers the simultaneous bounds on Weierstrass invariants,
Faltings height and the Tamagawa product.
-/

import Statements.SzpiroConjectureSharp
import P.Arithmetic.E.ExplicitWeierstrassConductorBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SharpSzpiroRationalProof.tower_eq : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.StatementData.expTower := rfl

theorem SharpSzpiroRationalProof.definitions_eq :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.ArithmeticResults.ConductorCount2.HasCoefficientOrders2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.ArithmeticResults.ConductorCount2.HasCuspAtOrigin2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.ArithmeticResults.ConductorCount2.cubicDisc2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.ArithmeticResults.ConductorCount2.HasStarOrders2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.ArithmeticResults.ConductorCount2.SatisfiesStarCondition2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.ArithmeticResults.ConductorCount2.IsModelOf2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SharpSzpiroRationalProof.two_cubic_definition_eq : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.ArithmeticResults.importedTwoCubic := rfl

theorem SharpSzpiroRationalProof.curve_area_eq : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.ArithmeticResults.importedCurveArea := rfl

theorem SharpSzpiroRationalProof.faltings_height_int_eq : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.ArithmeticResults.importedFaltingsHeightInt := rfl

theorem SharpSzpiroRationalProof.nonsingular_points_eq : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.ArithmeticResults.importedNonsingularPoints := rfl

theorem SharpSzpiroRationalProof.local_index_eq : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.ArithmeticResults.importedLocalIndex := rfl

theorem SharpSzpiroRationalProof.tamagawa_product_eq : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.ArithmeticResults.importedTamagawaProduct := rfl

theorem SharpSzpiroRationalProof.is_globally_minimal_eq : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.ArithmeticResults.ImportedIsGloballyMinimal := rfl

theorem SharpSzpiroRationalProof.size_root_eq : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.ArithmeticResults.importedSizeRoot := rfl

theorem SharpSzpiroRationalProof.integerConstant_eq : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.ArithmeticCore.ExplicitConstantsForm2.importedIntegerConstant
  rw [SharpSzpiroRationalProof.tower_eq]

theorem SharpSzpiroRationalProof.oggValues_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.ArithmeticResults.ConductorCount2.importedOggValues := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeI n, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeII, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIII, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIVStar, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIIIStar, h1, h2, h3⟩
    · exact ⟨W, _root_.ArithmeticResults.ConductorCount2.KodairaSymbol2.importedTypeIIStar, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SharpSzpiroRationalProof.conductorExponent_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.ArithmeticResults.ConductorCount2.importedConductorExponent := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.ArithmeticResults.ConductorCount2.importedConductorExponent
  rw [SharpSzpiroRationalProof.oggValues_eq]

theorem SharpSzpiroRationalProof.conductor_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.ArithmeticResults.ConductorCount2.importedConductor := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.ArithmeticResults.ConductorCount2.importedConductor
  first
    | (rw [SharpSzpiroRationalProof.conductorExponent_eq]; done)
    | (rw [SharpSzpiroRationalProof.conductorExponent_eq]; rfl)

theorem SharpSzpiroRationalProof.target_matches : SzpiroConjectureSharp.OverRationals =
    (type_of% @ArithmeticCore.EllipticCurves.ConductorBounds.importedRationalSzpiroBounds) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [SharpSzpiroRationalProof.conductor_eq, SharpSzpiroRationalProof.integerConstant_eq, SharpSzpiroRationalProof.size_root_eq, SharpSzpiroRationalProof.is_globally_minimal_eq,
        SharpSzpiroRationalProof.faltings_height_int_eq, SharpSzpiroRationalProof.tamagawa_product_eq]; done)
    | (rw [SharpSzpiroRationalProof.conductor_eq, SharpSzpiroRationalProof.integerConstant_eq, SharpSzpiroRationalProof.size_root_eq, SharpSzpiroRationalProof.is_globally_minimal_eq,
        SharpSzpiroRationalProof.faltings_height_int_eq, SharpSzpiroRationalProof.tamagawa_product_eq]; rfl)

theorem SharpSzpiroRationalProof.published_result : SzpiroConjectureSharp.OverRationals :=
  SharpSzpiroRationalProof.target_matches.mpr @ArithmeticCore.EllipticCurves.ConductorBounds.importedRationalSzpiroBounds
