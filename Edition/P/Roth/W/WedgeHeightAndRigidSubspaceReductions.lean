/- Reading edition
States a wedge height estimate under a successive minima gap and defines reductions
involving rigid subspaces, small normals, and vanishing subsums.
-/

module
public import P.Roth.E.ExceptionalSubspaceBoundAssembly
public import P.Roth.N.NormalHeightAndExponentRescaling
public import P.Roth.S.SubspaceAndRadicalBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def InitialWedgeHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralEntryBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
      (finiteIndex3 : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T archIndex finiteIndex3 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successiveMinima (LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -placeWeightSum (LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (placesNormProduct T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (discriminantHeight K h₁ + S₀) ≤ h →
      absoluteLogProjectiveHeight (wedge2 (initialRows x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def InitialWedgeHeightFromHypotheses : Prop :=
  ∀ (boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 : ℕ → ℕ → ℕ → ℕ), IntegralNormalHeightBound boundFun → SuccessiveMinimaProductBound C₃ →
    TriangularMinimaBasisBound degreeBound9 → CompoundMatrixIdentities → DeterminantMinProductBound → UltrametricDeterminantBound → ComplementaryWedgeNormal → InitialWedgeHeightBound (wedgeHeightBoundConstant boundFun C₃ degreeBound9)

def splitSubspaceCountBound (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def UniformSplitSubspaceFromHypotheses : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ), SuccessiveMinimaExist →
    SuccessiveMinimaProductBound C₃ → MinimaGapImpliesWedgeRigidity C₇ → RigidSubspaceHeightBound3 → SmallNormalToProperSubspace → IntegralFormScalingBound Cₛ → IntegralVectorScalingBound exponentFn →
    InitialWedgeHeightBound G → UniformSplitSubspaceBound (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn) splitSubspaceCountBound

def RigidTailForcesVanishingSubsum : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    ImportedIsRigid (sumAndCoordinateForms (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x

def UniformZeroSumProximityFromHypotheses : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ), SuccessiveMinimaExist →
    SuccessiveMinimaProductBound C₃ → MinimaGapImpliesWedgeRigidity C₇ → IntegralVectorScalingBound exponentFn → InitialWedgeHeightBound G → RigidTailForcesVanishingSubsum →
    UniformZeroSumProximityBound fun n d t => exceptionalSubspaceThreshold G C₃ C₇ (fun _ _ _ => 0) exponentFn n (n + 1) d t

end ArithmeticCore.Roth2.Subspace2
