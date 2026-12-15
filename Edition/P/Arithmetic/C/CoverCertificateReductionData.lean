/- Reading edition
Defines coordinate ratios, scaled polar values, normalized characteristic polynomials and
low-degree representations for a curve cover, then packages certificate data and its good
reduction properties at a finite place.
-/

module
public import P.Arithmetic.C.ChartPairArithmeticTables
public import P.Arithmetic.C.ChartReductionAndLocalLatticeEquality
public import P.Arithmetic.F.FrameCharacteristicPolynomialIdentities

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def WeightedBasisSetup.coverExponent (s : WeightedBasisSetup) : ℕ := 4 * s.σ.chartDegree2 ^ 2

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) (A B : s.σ.Γ)

def coordinateRatio4 (_C : ChartFrameData la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  evalLinearTriple e (la B) j / evalLinearTriple e (la A) 0

def scaledPolarValue : X.K := C.coordinateRatio4 A B 0 ^ s.σ.chartDegree2 * C.chartDerivative2 B

abbrev additional_joint_input_proof : X.F[X] := derivativeResultant2 s.σ.chartDegree2 (C.G A)

abbrev charPolyOfScaledPolar : X.F[X][Y] := (C.eventual_base_mem (.inl A)).charPoly (C.scaledPolarValue A B)

abbrev leadCoeffInv : X.F := (((C.charPolyOfScaledPolar A B).coeff 0).coeff (s.σ.chartDegree2 * s.σ.chartDegree2))⁻¹

abbrev normalizedConstantCoeff2 : X.F[X] := Polynomial.C (C.leadCoeffInv A B) * (C.charPolyOfScaledPolar A B).coeff 0

structure IsLowDegreeRep (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.chartDegree2
  eq : aevalAeval (C.chartX3 A) (C.chartY3 A) N = u

structure IsCoverCertificate (P : RationalEquationData X.F) : Prop where
  num : C.IsLowDegreeRep A P.num (C.coordinateRatio4 A B 1 * C.chartDerivative2 A)
  den : C.IsLowDegreeRep A P.den (C.coordinateRatio4 A B 0 * C.chartDerivative2 A)
  n_eq : P.n = C.additional_joint_input_proof A ^ s.coverExponent
  nonzero : MulCoeffOne P.degree12 P.poly8 P.n
  polar : C.IsLowDegreeRep A P.leftPoly3 (aeval (C.chartX3 A) P.n / C.chartDerivative2 A ^ s.σ.chartDegree2)
  eqn : P.χ = C.charPolyOfScaledPolar A B
  lcInv : P.lcInv = C.leadCoeffInv A B
  wronskian : C.IsLowDegreeRep A P.rightPoly3 (aeval (C.chartX3 A) (P.n * P.normalizedConstantCoeff ^ s.coverExponent) /
    aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.normalizedConstantCoeff ^ s.coverExponent).degree
  hCoeffDvd2 : P.normalizedConstantCoeff ^ s.coverExponent ∣ 1 - P.a * P.n

structure HasGoodReductionAt3 {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : MonicOfDegree (s.σ.chartDegree2 * s.σ.chartDegree2) (C.normalizedConstantCoeff2 A B)
  coprime : ∃ m n : (X.place l hl).reduction.baseValuationSubring[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.closure2) = (C.normalizedConstantCoeff2 A B).map (algebraMap X.F X.closure2) ∧
    n.map (algebraMap _ X.closure2) = (C.additional_joint_input_proof A).map (algebraMap X.F X.closure2)
  ratio_mem : ∀ j, algebraMap X.K X.L (C.coordinateRatio4 A B j) ∈ (X.place l hl).reduction.W
  hReductionOne : (X.place l hl).reduction.valuation4 (algebraMap X.K X.L (C.coordinateRatio4 A B 0)) = 1
  valuation_differential_eq_exp_divisor :
    (X.place l hl).reduction.valuation4 (algebraMap X.K X.L (derivativeWrt X.F (C.chartX3 A) (C.chartX3 B))) = 1

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
