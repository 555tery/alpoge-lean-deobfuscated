/- Reading edition
Combines root constant term estimates, Taylor identities, nearest critical point
arguments, and nonarchimedean exponent induction to establish the root logarithmic
derivative reduction.
-/

import P.Arithmetic.T.TangentHeightReductionFramework
import P.Arithmetic.C.CoprimeNaturalAbsoluteValue
import P.Arithmetic.R.RationalExponentsOfRootNorms
import P.Arithmetic.W.WeightedLogDerivativeCongruence
import P.Arithmetic.V.ValuationExponentInduction
import P.Arithmetic.T.TaylorRootLogRatioIdentities
import P.Arithmetic.N.NonzeroRootConstantCoefficient
import P.Arithmetic.A.AffineRootAndCriticalPointNormalization
import P.Arithmetic.N.NearestCriticalShiftConstruction

namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial ArithmeticCore.One ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

private theorem congruence_of_auxiliary_bounds (hU : NonzeroRootHasNonzeroConstantCoeff) (hT :
    TranslatedRootLogDerivIdentity) (hN : RootRescalingAtNearestCriticalPoint) (hP : HasseCenterOfInvariantsAndCharpoly)
    (hC : coprimeNatAbsValueOne) (h₂ : rootNormRationalExponent) (h₃ : weightedLogDerivCongruence) (hS :
        ValuationExponentPropagation) : rootLogDerivExponentReduction := by
  intro hBase hSp hB L _ _ _ w d n q N ρ g x hn hg hHomogMonic hx hx0 hsym hq hqAux hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp hBase hU) h₂ h₃
  have base : rootExponentConclusion w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, rootExponentConclusion w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hHomogMonic (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem congruence2 : rootLogDerivExponentReduction :=
  congruence_of_auxiliary_bounds constant_coeff_ne_zero_of_nonzero_root taylor_log_ratio_identity rescaled_nearest_root
      shift_assembly natCast_eq_one_of_coprime root_exponent_q_integral tangent_ratio_congruence
      valuation_exponent_propagation

end ArithmeticCore.UniformExplicitBoundsForm
