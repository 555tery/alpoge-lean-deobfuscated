/- Reading edition
Proves elementary natural-number inequalities between explicit parameter functions and
combines them with assumed estimates to bound a final quantity by an explicit product
formula.
-/

import P.Arithmetic.U.UniformArithmeticVanishingBounds
import P.ExplicitBounds.E.ExplicitCurveReductionStatements

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem five_le_size (a N : ℕ) : 5 ≤ ArithBounds.Curves2.relationWeightCutoff a N := Nat.le_add_left 5 _

theorem base_size_add_one_le_size (a N : ℕ) : ArithBounds.Curves2.witnessWeightBound a N + 1 ≤
    ArithBounds.Curves2.relationWeightCutoff a N := by
  unfold ArithBounds.Curves2.relationWeightCutoff
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem size_le_selection_size (a N d : ℕ) : ArithBounds.Curves2.relationWeightCutoff a N ≤
    ArithBounds.Curves2.curveSelectionDegreeBound a N d := by
  unfold ArithBounds.Curves2.curveSelectionDegreeBound
  nlinarith [Nat.zero_le (ArithBounds.Curves2.relationWeightCutoff a N)]

theorem two_mul_degree_mul_size_le_selection_size (a N d : ℕ) : 2 * d * ArithBounds.Curves2.relationWeightCutoff a N ≤
    ArithBounds.Curves2.curveSelectionDegreeBound a N d := by
  unfold ArithBounds.Curves2.curveSelectionDegreeBound
  nlinarith [Nat.zero_le (ArithBounds.Curves2.relationWeightCutoff a N)]

theorem five_mul_degree_le_selection_size (a N d : ℕ) : 5 * d ≤ ArithBounds.Curves2.curveSelectionDegreeBound a N d := by
  have := five_le_size a N
  unfold ArithBounds.Curves2.curveSelectionDegreeBound
  nlinarith

theorem five_le_selection_size (a N d : ℕ) : 5 ≤ ArithBounds.Curves2.curveSelectionDegreeBound a N d :=
    le_trans (five_le_size a N) (size_le_selection_size a N d)

theorem bound_of_prime_selection {boundFn2 : ℕ → ℕ → ℕ →
    ℕ} (hF : ArithBounds.Curves2.LargeHeightReductionStatement boundFn2) (hA :
    ArithBounds.Curves2.SingleWittWitnessStatement) (hP : ArithBounds.Curves2.ProductWittWitnessStatement)
    {a N d J₀ Q : ℕ}
    (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (ArithBounds.Curves2.curveSelectionDegreeBound a N d) J₀ Q) :
    weightedCurveHeightBound a N d ((boundFn2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, paramIndex, m0, z, tauExt, M, hJLe, hJQ, hTauNonneg, hz, hρ, hnx, hγ, hMBound, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hSigma, hkp, -, hv⟩ := hO F hd J z (ArithBounds.Curves2.curveRelations paramIndex m0) (fun _ =>
      0) (fun _ => ArithBounds.Curves2.witnessWeightBound a N + 1)
    (fun l => tauExt * ArithBounds.Curves2.fiveVariableWeights a l) (fun _ =>
        d * ArithBounds.Curves2.witnessWeightBound a N * tauExt) M hJLe hJQ hz hρ
    (fun j _ => ⟨le_trans (base_size_add_one_le_size a N) (size_le_selection_size a N d), hnx, by positivity, hγ⟩)
    hMBound hMk
  have hk : ArithBounds.Curves2.relationWeightCutoff a N < p := lt_of_le_of_lt (size_le_selection_size a N d) hkp
  obtain ⟨poly, hPoly, hPowNeZero⟩ := hP a N d (ArithBounds.Curves2.curveSelectionDegreeBound a N d) p σ
      paramIndex m0 z tauExt hTauNonneg (two_mul_degree_mul_size_le_selection_size a N d) fun i => by
    obtain ⟨α', β', alpha, hFBound, hDAux, hDistBound, hxz, hx, hm, hEval⟩ := hp p (σ i) hSigma hkp
    exact hA a N p hk (paramIndex.map (MvPolynomial.map (σ i))) (σ i m0) (fun l =>
        σ i (z l)) α' β' alpha hFBound hDAux hDistBound hxz hx hm hEval
  exact hPowNeZero (hv poly hPoly)

end ArithmeticCore.D

namespace ArithmeticCore.D

def coordinateUpdateGramConstant (B growthBound2 : ℕ → ℕ) (boundFn2 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  boundFn2 a N d * (B (growthBound2 (ArithBounds.Curves2.curveSelectionDegreeBound a N d)) + (B (growthBound2
      (ArithBounds.Curves2.curveSelectionDegreeBound a N d)) + 1) * growthBound2
      (ArithBounds.Curves2.curveSelectionDegreeBound a N d) + 1)

theorem coordinate_update_gram_bound_of_vanishing {B growthBound2 : ℕ → ℕ} {boundFn2 : ℕ → ℕ → ℕ →
    ℕ} (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction growthBound2)
    (hF : ArithBounds.Curves2.LargeHeightReductionStatement boundFn2) (hA :
        ArithBounds.Curves2.SingleWittWitnessStatement) (hP : ArithBounds.Curves2.ProductWittWitnessStatement) :
        WeightedCurveHeightBoundFamily (coordinateUpdateGramConstant B growthBound2 boundFn2) := by
  intro a N d
  have h5 := five_le_selection_size a N d
  have hKBound := five_mul_degree_le_selection_size a N d
  generalize hk : ArithBounds.Curves2.curveSelectionDegreeBound a N d = k at h5 hKBound
  have hs := hO.1 k
  have hKLeBlockSize : k ≤ growthBound2 k := le_trans (by nlinarith) hs
  have hc : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 k (B (growthBound2 k)) ((B (growthBound2 k) + 1) * growthBound2 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact bound_of_prime_selection hF hA hP hc

end ArithmeticCore.D
