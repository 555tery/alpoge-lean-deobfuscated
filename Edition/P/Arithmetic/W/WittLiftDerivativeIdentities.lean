/- Reading edition
Computes lifted Witt evaluations of polynomial expressions on a plane curve, relating them
to reduced derivative brackets and to a quotient numerator for a rational function with
known numerator and denominator.
-/

module
public import P.Arithmetic.W.WittPolynomialRemainderEvaluation
public import P.Arithmetic.W.WittLiftsAndFrobeniusDerivations
public import P.Arithmetic.B.BivariateCurveDerivationRules

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] {M : WittCurveModel p k K A} {x y : A} {G : (WittTwo p k)[X][Y]}

theorem lift_eval_mul_derivative_pow (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.secondCoordinate x = 0)
    (Q : (WittTwo p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (reduceCoeffs2 G)) ^ p * φ.secondCoordinate (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (wittDerivativeBracket G Q) := by
  have hx : φ.hom x = teichmuller2 (M.red x) := by
    rw [eq_teichmuller_of_secondCoeff_zero hφ, φ.homRed]
  have key : ∀ P : (WittTwo p k)[X][Y], φ.secondCoordinate (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (secondCoordPolynomial P) +
        aevalAeval (M.red x) (M.red y) (derivative (reduceCoeffs2 P)) ^ p * φ.secondCoordinate y := by
    intro P
    rw [CompatibleReductionLift.secondCoordinate, φ.hom_aevalAeval, hx, second_coord_eval_teichmuller_left, φ.homRed]
    rfl
  have h0 := key G
  rw [hG, CompatibleReductionLift.secondCoordinate, map_zero, secondCoeff_zero] at h0
  rw [key Q, wittDerivativeBracket, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (reduceCoeffs2 Q))) ^ p * h0

theorem lift_eval_quotient_numerator {d : Derivation k K K} (hd : d M.base_proof = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (WittTwo p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.secondCoordinate x' = 0) :
    ψ.secondCoordinate x * aevalAeval (M.red x) (M.red y) (weightedCurveOperator (reduceCoeffs2 G) (reduceCoeffs2 den)
        (reduceCoeffs2 num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (wittQuotientNumerator G num den) := by
  obtain ⟨φ, hφ⟩ := M.exists_lift_second_coord_zero hx
  have hGBound3 : aevalAeval (M.red x) (M.red y) (reduceCoeffs2 G) = 0 := by
    rw [← M.red_aevalAeval, hG, map_zero]
  have e1 := lift_eval_mul_derivative_pow hG hφ num
  have e2 := lift_eval_mul_derivative_pow hG hφ den
  have e3 := φ.second_coord_mul x' (aevalAeval x y den)
  rw [h, M.red_aevalAeval] at e3
  have hEstimate12 : M.red x' * aevalAeval (M.red x) (M.red y) (reduceCoeffs2 den) =
      aevalAeval (M.red x) (M.red y) (reduceCoeffs2 num) := by
    rw [← M.red_aevalAeval, ← M.red_aevalAeval, ← map_mul, h]
  have hRelBound := M.second_coord_sub_eq_coord_factor hd φ ψ x
  have hSix2 := M.second_coord_sub_eq_coord_factor hd φ ψ x'
  rw [hφ, sub_zero] at hRelBound
  rw [hψ] at hSix2
  set g := aevalAeval (M.red x) (M.red y) (derivative (reduceCoeffs2 G))
  set Lower2 := aevalAeval (M.red x) (M.red y) (reduceCoeffs2 den)
  set IsPlaneNorm := aevalAeval (M.red x) (M.red y) (reduceCoeffs2 num)
  set ξ := M.red x'
  have hl : d IsPlaneNorm = ξ * d Lower2 + Lower2 * d ξ := by
    rw [← hEstimate12, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := eval_curveDerivation_mul_dx d hGBound3 (reduceCoeffs2 num)
  have hd' := eval_curveDerivation_mul_dx d hGBound3 (reduceCoeffs2 den)
  have hSeven : aevalAeval (M.red x) (M.red y) (weightedCurveOperator (reduceCoeffs2 G) (reduceCoeffs2 den) (reduceCoeffs2 num)) *
      d (M.red x) = g * Lower2 ^ 2 * d ξ := by
    simp only [weightedCurveOperator, map_sub, map_mul]
    linear_combination Lower2 * hn - IsPlaneNorm * hd' + g * Lower2 * hl + g * d Lower2 * hEstimate12
  have hFirstPow := congrArg (· ^ p) hSeven
  have hSecondPow := congrArg (· ^ p) hEstimate12
  rw [wittQuotientNumerator, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (weightedCurveOperator (reduceCoeffs2 G) (reduceCoeffs2 den) (reduceCoeffs2 num))) ^ p * hRelBound
      + (ψ.secondCoordinate M.coord - φ.secondCoordinate M.coord) * hFirstPow - g ^ p * Lower2 ^ p * Lower2 ^ p * hSix2 - Lower2 ^ p * e1
      + IsPlaneNorm ^ p * e2 + g ^ p * Lower2 ^ p * e3 + g ^ p * φ.secondCoordinate (aevalAeval x y den) * hSecondPow

end ArithmeticCore.FrobeniusProjectiveFiltration
