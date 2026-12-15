/- Reading edition
Combines prime selection, vanishing estimates and auxiliary polynomial constructions to
obtain an explicit uniform height bound for weighted curves.
-/

import P.ExplicitBounds.L.LargeHeightIntegralCurveReduction
import P.ExplicitBounds.T.TowerApproximationNonvanishing
import P.ExplicitBounds.F.FromHomogenizationToWittWitnesses
import P.ExplicitBounds.P.ProductsOfWittWitnessesAcrossEmbeddings
import P.ExplicitBounds.E.ExplicitSelectionBound
import P.ExplicitBounds.A.ArithmeticCodingReduction
import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2
import P.Arithmetic.E.ExplicitParameterInequalities

noncomputable section

namespace ArithBounds.Curves2

open ArithmeticCore ArithmeticCore.D

theorem bound_of_prime_selection {boundFn2 : ℕ → ℕ → ℕ → ℕ} (hF : LargeHeightReductionStatement boundFn2) (hA :
    SingleWittWitnessStatement)
    (hP : ProductWittWitnessStatement) {a N d J₀ Q : ℕ}
    (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (curveSelectionDegreeBound a N d) J₀ Q) :
    weightedCurveHeightBound a N d ((boundFn2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, integralModel, m0, z, weightScale, M, hJLe, hDiscriminantTermLeJ, hTauNonneg, hz, hρ, hnx, hγ,
      hExcludedIntegerNe, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, hPrimeAvoidsExcluded, hkp, -, hUniversalVanishing⟩ := hO F hd J z (curveRelations integralModel m0) (fun _ => 0)
    (fun _ => witnessWeightBound a N + 1) (fun l => weightScale * fiveVariableWeights a l)
    (fun _ => d * witnessWeightBound a N * weightScale) M hJLe hDiscriminantTermLeJ hz hρ
    (fun _ _ => ⟨(D.base_size_add_one_le_size a N).trans
      (D.size_le_selection_size a N d), hnx, by positivity, hγ⟩) hExcludedIntegerNe hMk
  have hk : relationWeightCutoff a N < p :=
    (D.size_le_selection_size a N d).trans_lt hkp
  obtain ⟨productWitness, hProductInNull, hProductEvaluationNe⟩ :=
      hP a N d (curveSelectionDegreeBound a N d) p σ integralModel m0 z weightScale hTauNonneg
    (D.two_mul_degree_mul_size_le_selection_size a N d) fun i => by
      obtain ⟨α', β', reducedLambda, hWittRingAdmissible, hReducedCurveData, hDerivativeNormAtInfinityNe, hxz,
          hx, hm, hLiftedRelationsVanish⟩ := hp p (σ i) hPrimeAvoidsExcluded hkp
      exact hA a N p hk (integralModel.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        reducedLambda hWittRingAdmissible hReducedCurveData hDerivativeNormAtInfinityNe hxz hx hm hLiftedRelationsVanish
  exact hProductEvaluationNe (hUniversalVanishing productWitness hProductInNull)

def curveHeightBoundFromEstimates (B growthBound2 : ℕ → ℕ) (boundFn2 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  boundFn2 a N d * (B (growthBound2 (curveSelectionDegreeBound a N d)) +
    (B (growthBound2 (curveSelectionDegreeBound a N d)) + 1) * growthBound2 (curveSelectionDegreeBound a N d) + 1)

theorem coordinate_update_gram_bound_of_vanishing {B growthBound2 : ℕ → ℕ} {boundFn2 : ℕ → ℕ → ℕ → ℕ} (hB : uniformIntegerVanishing B)
    (hO : numberFieldVanishingReduction growthBound2)
    (hF : LargeHeightReductionStatement boundFn2) (hA : SingleWittWitnessStatement) (hP : ProductWittWitnessStatement) :
    WeightedCurveHeightBoundFamily (curveHeightBoundFromEstimates B growthBound2 boundFn2) := by
  intro a N d
  have h5 := D.five_le_selection_size a N d
  have hDegreeData := D.five_mul_degree_le_selection_size a N d
  generalize hk : curveSelectionDegreeBound a N d = k at h5 hDegreeData
  have hKLeBound : k ≤ growthBound2 k := le_trans (by nlinarith) (hO.1 k)
  have hc : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 k (B (growthBound2 k)) ((B (growthBound2 k) + 1) * growthBound2 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact bound_of_prime_selection hF hA hP hc

theorem single_witt_witness : SingleWittWitnessStatement :=
  witt_witness_of_homogenization tower_auxiliary_nonvanishing

def curveHeightBoundFromCoordinates (baseBound5 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  curveHeightBoundFromEstimates selectionBound IntegralCoordinateTransfer.transferBound (integralReductionThreshold baseBound5)

def explicitCurveHeightBound : ℕ → ℕ → ℕ → ℕ := curveHeightBoundFromCoordinates cubicConstant

theorem coordinate_update_gram_bound : WeightedCurveHeightBoundFamily explicitCurveHeightBound :=
  coordinate_update_gram_bound_of_vanishing uniformIntegerVanishing_selectionBound
      IntegralCoordinateTransfer.code_size_satisfies_reduction large_height_integral_reduction
    single_witt_witness combine_witt_witnesses

theorem auxiliary_arithmetic_input : weightedCurveHeightBoundExists :=
  fun a N d => ⟨_, coordinate_update_gram_bound a N d⟩

end ArithBounds.Curves2
