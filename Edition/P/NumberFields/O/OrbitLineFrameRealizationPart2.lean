/- Reading edition
Defines orbit line realizations, tagged Witt rows, coordinate renamings and weighted frame
combinations together with their transported coordinate gradings.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

structure OrbitLineRealization (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteRankModel.{0} (PrimeFieldClosure p)
  X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))
  φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel
  hφ : FiniteRankModel.PreservesDim φ
  val : ∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) N
  Λ : WittOrbitLines X

def positiveIndex (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def taggedWittRow {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : WittCoordinates3 p :=
    ∑ k, Finsupp.single (positiveIndex A k) (r k)

open Classical in
def chooseBasisRenaming {A : Type} [Fintype A] (m : ℕ) (Z : A → SampleDomain → ZMod (p ^ (m + 1))) : finiteRenamingGroup :=
  if h : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ) (basisVector
      (positiveIndex A k) : LevelVector p m)) = Z k then h.choose else 1

def orbitFrameCombination {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) :
    WittFrameCombination W (m + 1) :=
  fun {_ _} _ _ Z w a => chooseBasisRenaming m Z • PrimeCoordinates.coneSum Finset.univ fun α =>
      PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • mapFilt R.hφ (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1))

def renamedCoordGrading {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m)
    (h : finiteRenamingGroup) (a : ℕ) : GradingRep W.M :=
  GradingRep.map (R.hφ.comp (W.hActDim h)) (R.X.coordGrading a)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
