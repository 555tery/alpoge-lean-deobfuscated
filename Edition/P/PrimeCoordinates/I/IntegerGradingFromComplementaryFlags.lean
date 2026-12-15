/- Reading edition
Extends an integer grading using an antitone family complementary to both tails, realizing
that family by transformed upper tails and preserving suitably compatible subobjects.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities
import P.PrimeCoordinates.U.UnipotentFlagsAndBinomialConjugates

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

omit [Infinite K] in
theorem exists_grading_extension_of_complements (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P) (c₁ : ∀ i,
    IsCompl (P i) (G.lowerTail i))
    (c₂ : ∀ i, IsCompl (P i) (G.upperTail (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K 1 1 n)) ≤ P (j - n)) :
    ∃ S : GradedSL2Data M, S.toIntegerGrading = G ∧ (∀ i, (G.upperTail i).mapEnd (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitAlong (P i) (G.lowerTail i) T) → (∀ i, IsSplitAlong (P i) (G.upperTail (-i)) T) →
        S.BoundedTensorSublattice T := by
  obtain ⟨U, u, hu⟩ := GradedUnipotent.exists_rounded_family G anti c₁ k₁
  obtain ⟨V, v, hVProp⟩ := GradedUnipotent.exists_rounded_family G.reverse2 anti (fun i =>
      GradedUnipotent.reverse_lowerTail G i ▸ c₂ i) fun n j => by
    have : (fun i => binomialSequence K (-1) 0 n (-i - 1)) = binomialSequence K 1 1 n := funext fun i => by
      simp only [binomialSequence]
      congr 2
      ring
    rw [GradedUnipotent.reverse_diagonal, this]
    exact k₂ n j
  have top : ∀ i (l : ℕ), G.reverse2.π (-(i + l) - 1 + l) = G.π i := fun i l => congrArg G.π (by ring)
  refine ⟨⟨G, U, V, u, v, hu.zero, hVProp.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_, fun β i j hij => ?_,
    hu.add, hVProp.add, fun i => ?_⟩, rfl, hu.flag, fun T hT h₁ h₂ => ⟨hT, fun l => ⟨hu.diagonal_equalizer_stable T hT h₁ l, ?_⟩⟩⟩
  · simpa only [top, GradedUnipotent.reverse_proj] using hVProp.deg (-(i + l) - 1) l
  · simpa only [top, GradedUnipotent.reverse_proj] using hVProp.low β (-(i + l) - 1) l
  · simpa only [GradedUnipotent.reverse_proj] using hVProp.up β (-i - 1) (-j - 1) (by omega)
  · rw [hu.flag, ← G.reverse_upperTail, hVProp.flag]
  · exact hVProp.diagonal_equalizer_stable T (fun i => hT _) (fun i => GradedUnipotent.reverse_lowerTail G i ▸ h₂ i) l
end AuxiliaryTheory.PrimeCoordinates
