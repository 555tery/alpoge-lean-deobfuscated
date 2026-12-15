/- Reading edition
The proof checks that the binary polynomial evaluations and the three integer pairing
predicates agree definitionally with their imported counterparts. The imported proofs of
pairing uniqueness, exclusion of exactly ℕ as the image of ℤ² and nonexistence of an
integer pairing then form the required conjunction.
-/

import Statements.FueterPolyaConjecture
import P.Arithmetic.S.ShafarevichPairingConsequences

theorem FueterPolyaIntegerProof.definitions_eq :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.ArithmeticCore.Deduction2.BinaryValues2.BinaryPolynomial2 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.ArithmeticCore.Deduction2.BinaryValues2.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.ArithmeticCore.Deduction2.BinaryValues2.BinaryRangeNeNaturals ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.ArithmeticCore.Deduction2.BinaryValues2.PairingUnique2 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.ArithmeticCore.Deduction2.BinaryValues2.NoIntPairing2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FueterPolyaIntegerProof.target_matches :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @ArithmeticCore.Deduction2.BinaryValues2.importedPairingUniquenessTheorem) ∧
      (type_of% @ArithmeticCore.Deduction2.BinaryValues2.binary_range_ne_naturals) ∧
      (type_of% @ArithmeticCore.Deduction2.BinaryValues2.importedNoIntPairingTheorem)) :=
  rfl

theorem FueterPolyaIntegerProof.published_result : FueterPolyaConjecture.IntegerStatement :=
  ⟨@ArithmeticCore.Deduction2.BinaryValues2.importedPairingUniquenessTheorem,
    @ArithmeticCore.Deduction2.BinaryValues2.binary_range_ne_naturals,
    @ArithmeticCore.Deduction2.BinaryValues2.importedNoIntPairingTheorem⟩
