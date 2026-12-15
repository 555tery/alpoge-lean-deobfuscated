/- Reading edition
Shows that a shift bound for an antitone family under binomial coefficient operators with
parameters (−1,−1) extends to the parameter choices (−1,0) and (1,1), alongside a step
estimate for curve lines.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
import P.PrimeCoordinates.S.ScaledProjectiveFiberAtOne
import P.PrimeCoordinates.F.FiltrationShiftBoundsForBinomialOperators

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem IsProjectiveTripleExtension.localPairScore {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L)
    (ha : hasAtomlessProjectiveLaws p L) (j : ℕ) (G : IntegerGrading M)
    (hG : ∀ i : ℤ, G.upperTail i = (L (0 : K)).step (i / p ^ j) ∧ G.lowerTail i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have of_equiv2 : Filtration2.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    BinomialFiltrationBounds.projective_embedding_zero (K := K) p ▸ hL.of_equiv2 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).extendedGroupLaw {a} = 0 := BinomialFiltrationBounds.projective_embedding_zero (K := K) p ▸ ha (0 : ZMod p)
  let S : BinomialFiltrationBounds.AffineWeightedSystem M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => FiniteRankModel.isCompl_step_one_sub_ceil of_equiv2 (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.localPairScore p rfl ha₀ (v := (1, 1)) (by simp) (BinomialFiltrationBounds.dist_genericFiber_le p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem binomial_step_bounds_extend (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K 1 1 n)) ≤ P (j - n) :=
  ⟨BinomialFiltrationBounds.neg_choose_shift_bound G anti h, BinomialFiltrationBounds.pos_shift_choose_shift_bound G h⟩
end AuxiliaryTheory.PrimeCoordinates
