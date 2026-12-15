/- Reading edition
Converts abc-type inequalities into polynomial discriminant, field height, homogeneous
radical and integer evaluation radical bounds, and proves each resulting composed constant
is computable.
-/

module
public import P.Consequences.P.PrimitiveRecursiveBoundFunctions
public import P.Consequences.C.ComposedComputableHeightConstants
public import P.Consequences.C.ComputableBinaryRadicalConstants
public import P.Consequences.P.PolynomialRadicalBoundSpecializations

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

theorem linear_disc_poly_bound_of_abc {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, FieldInequalityAt d (1 / ((m : ℝ) + 1)) (A d m)) :
    LinearDiscriminantPolynomialBound (composedConstUniform polynomialTransferDenominator polynomialTransferConstant A) :=
  composed_bound_uniform number_field_polynomial_transfer hA

theorem computable_composedConstUniform {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => composedConstUniform polynomialTransferDenominator polynomialTransferConstant
        A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  composedConstUniform_computable primrec_degreeBound.to_comp primrec_exponentBound.to_comp hA

theorem normalized_disc_poly_bound_of_sharp {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, SharpInequalityAt2 d (1 / ((m : ℝ) + 1)) (C' d m)) :
    NormalizedDiscriminantPolyBound (composedConstSharp polynomialTransferDenominator polynomialTransferConstant C') :=
  composed_bound_sharp number_field_polynomial_transfer hC

theorem computable_composedConstSharp {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      composedConstSharp polynomialTransferDenominator polynomialTransferConstant C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  composedConstSharp_computable primrec_degreeBound.to_comp primrec_exponentBound.to_comp hC

theorem field_poly_height_bound (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : NumberFieldHeightRadicalBound F K) :
    FixedFieldPolynomialHeightBound F (composedConstField polynomialTransferDenominator polynomialTransferConstant K) :=
  composed_bound_field F number_field_polynomial_transfer hK

theorem computable_composedConstField {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => composedConstField polynomialTransferDenominator polynomialTransferConstant K p.1 p.2.1 p.2.2 :=
  composedConstField_computable primrec_degreeBound.to_comp primrec_exponentBound.to_comp hK

theorem homogeneous_radical_with_denominator {K : ℕ → ℕ} (hK : ∀ m : ℕ, AbcInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    HomogeneousRadicalWithDenominator (binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K) :=
  binary_radical_bound_of_modulus number_field_polynomial_transfer hK

theorem computable_binaryRadicalConstant2 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K p.1 p.2.1 p.2.2 :=
  computable_binaryRadicalConstant primrec_degreeBound.to_comp primrec_exponentBound.to_comp hK

theorem homogeneous_radical_bound {K : ℕ → ℕ} (hK : ∀ m : ℕ, AbcInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    HomogeneousRadicalBound (fun e H n => binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K e H n + 1) :=
  homogeneous_bound_of_den_radical (homogeneous_radical_with_denominator hK)

theorem integer_evaluation_radical_bound {K : ℕ → ℕ} (hK : ∀ m : ℕ, AbcInequalityAt (1 / ((m : ℝ) + 1)) (K m)) :
    IntegerEvaluationRadicalBound (binaryRadicalConstant polynomialTransferDenominator polynomialTransferConstant K) :=
  integer_bound_of_den_radical (homogeneous_radical_with_denominator hK)

end ArithmeticResults
