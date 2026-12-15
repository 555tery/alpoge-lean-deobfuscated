/- Reading edition
Specifies how product distribution bounds and modular approximations behave under
restriction, renaming, coupling, coordinate updates and surjective additive maps,
including an entropy bound for differences.
-/

import P.Arithmetic.I.IntegerCoordinateLawsAndModularApproximation
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

def profileRestriction : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ),
  JointLawApproximation Z z π → ∀ e : τ ↪ σ, JointLawApproximation (Z ∘ e) (z ∘ e) π

def profileMarginal : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ),
  JointLawApproximation Z z π → ∀ α, Sized2 (Z α) (z α) π

def profileRenaming : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ),
  JointLawApproximation Z z π → ∀ g : finiteRenamingGroup, JointLawApproximation (renameFamily2 g Z) z π

def profileTransferByDisagreement : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (z : σ → ℝ) (π π' : ℝ),
  JointLawApproximation Z z π → (∀ α, Loc (Z' α)) → IsAdapted Z Z' π' → JointLawApproximation Z' z (π + π')

def disagreementUnderFunctions : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (π : ℝ), IsAdapted Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, IsAdapted (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def sizedTailBound : Prop := ∀ (X : IntegerObservable) (x π : ℝ), Sized2 X x π → prob (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def profileBoundedCoordinateShift : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ →
    ℝ) (π : ℝ), JointLawApproximation Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    JointLawApproximation (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def freshProductFamilyExistence : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset CoordSlot) (w : τ → ℝ),
  ∃ (V : τ → IntegerObservable) (I' : Finset CoordSlot), Disjoint I I' ∧ HasEntropyCost V w I'

def profileExtensionByShiftedFamily : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → IntegerObservable) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → IntegerObservable) (w N : τ → ℝ) (I I' : Finset CoordSlot),
  HasEntropyCost V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set CoordSlot)) → (∀ α, DependsOn (Z α) (I : Set CoordSlot)) →
  JointLawApproximation Z z π → (∀ β, 0 ≤ N β) → prob (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  JointLawApproximation (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def jointLawExtensionByFreshFamily : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ →
    IntegerObservable) (V V' : τ → IntegerObservable) (w : τ → ℝ)
  (I I' K K' : Finset CoordSlot),
  HasEntropyCost V w I' → HasEntropyCost V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set CoordSlot)) →
  (∀ α, DependsOn (Z' α) (K : Set CoordSlot)) → extendedGroupLaw Z = extendedGroupLaw Z' →
      extendedGroupLaw (Sum.elim Z V) = extendedGroupLaw (Sum.elim Z' V')

def finiteSupportRenamingCoupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (I : Finset CoordSlot) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set CoordSlot)) → (∀ α, DependsOn (Z' α) (I : Set CoordSlot)) →
      totalVariationDistance (extendedGroupLaw Z) (extendedGroupLaw Z') ≤ π →
  ∃ g : finiteRenamingGroup, Renaming g.1 I ∧ IsAdapted (renameFamily2 g Z) Z' π

def localRenamingCoupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → totalVariationDistance (extendedGroupLaw Z) (extendedGroupLaw Z') ≤ π →
      ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) Z' π

def centeredCoordinateCoupling : Prop := ∀ (X : IntegerObservable) (x π : ℝ), Sized2 X x π → 0 ≤ x →
  ∃ g : finiteRenamingGroup, prob (fun ω => rename2 g (PrimeCoordinates.centeredCoord x 0) ω ≠ X ω) ≤ π

def profileToUniformResidues : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (z : σ →
    ℝ) (π : ℝ), JointLawApproximation Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → ControlData Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def modApproxExistence : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IntegerObservable) (π : ℝ),
  (∀ α, Loc (Z α)) → ControlData Z (fun _ => q) π → ∃ E, ModApprox q Z E π

def modApproxWithFreshSupport : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (I K : Finset CoordSlot) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set CoordSlot)) → ControlData Z (fun _ => q) π →
  ∃ (E : σ → SampleDomain → ZMod q) (I' : Finset CoordSlot), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I :
      Set CoordSlot) ∪ I')) ∧ ModApprox q Z E π

def modApproxTransferByDisagreement : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ →
    IntegerObservable) (E : σ → SampleDomain → ZMod q)
  (p π : ℝ), ModApprox q Z E p → IsAdapted Z Z' π → ModApprox q Z' E (p + π)

def modApproxRenaming : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (E : σ → SampleDomain → ZMod q) (p : ℝ),
  ModApprox q Z E p → (∀ α, Loc (Z α)) → ∀ g : finiteRenamingGroup, ModApprox q (renameFamily2 g Z) (fun α => rename2 g (E α)) p

def modApproxSurjectiveAdditiveMap : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → IntegerObservable) (E : σ → SampleDomain → ZMod q) (p : ℝ) (Y : τ → IntegerObservable) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ModApprox q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ModApprox q Y (fun β ω => Φ (fun α => E α ω) β) p

def modApproxCoordinateUpdate : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (E : σ → SampleDomain → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ModApprox q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ModApprox q (transvectionElem Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def modApproxCoordinateUpdateInverse : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (E' : σ → SampleDomain → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ModApprox q (transvectionElem Z α γ β χ) E' p →
  ∃ E, ModApprox q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def modApproxDifferenceEntropyBound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (E E' : σ → SampleDomain → ZMod q)
  (p p' : ℝ), ModApprox q Z E p → ModApprox q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  PrimeCoordinates.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def disagreementSymmetry : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (π : ℝ), IsAdapted Z Z' π → IsAdapted Z' Z π

def disagreementTriangle : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → IntegerObservable) (π π' : ℝ),
    IsAdapted Z Z' π → IsAdapted Z' Z'' π' → IsAdapted Z Z'' (π + π')

def ModularApproximationMonotonicity : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ →
    IntegerObservable) (E : σ → SampleDomain → ZMod q) (p p' : ℝ),
  ModApprox q Z E p → p ≤ p' → ModApprox q Z E p'

def modApproxRestriction : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → IntegerObservable) (E : σ → SampleDomain → ZMod q) (p : ℝ), ModApprox q Z E p → ∀ e : τ ↪ σ, ModApprox q (Z ∘ e) (E ∘ e) p

def disagreementRenaming : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (π : ℝ) (g : finiteRenamingGroup),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → IsAdapted Z Z' π → IsAdapted (renameFamily2 g Z) (renameFamily2 g Z') π

def renameFamilyComposition : Prop := ∀ {σ : Type} (g g' : finiteRenamingGroup) (Z : σ → IntegerObservable),
    renameFamily2 (g * g') Z = renameFamily2 g (renameFamily2 g' Z)

def profileErrorMonotonicity : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) (z : σ →
    ℝ) (π π' : ℝ), JointLawApproximation Z z π → π ≤ π' → JointLawApproximation Z z π'

def profileCoordinateShear : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ →
    ℝ) (π : ℝ), JointLawApproximation Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, JointLawApproximation (transvectionElem Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def commonProfileRenamingCoupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → IntegerObservable) (z : σ → ℝ) (π π' : ℝ),
  JointLawApproximation Z z π → JointLawApproximation Z' z π' → ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) Z' (π + π')

def wittCoordinateLaws : Prop :=
  profileRestriction ∧ profileMarginal ∧ profileRenaming ∧ profileTransferByDisagreement ∧ disagreementUnderFunctions ∧
      sizedTailBound ∧ profileBoundedCoordinateShift ∧ freshProductFamilyExistence ∧ profileExtensionByShiftedFamily ∧
      disagreementRenaming ∧ renameFamilyComposition ∧
  finiteSupportRenamingCoupling ∧ localRenamingCoupling ∧ centeredCoordinateCoupling ∧ profileToUniformResidues ∧
      modApproxExistence ∧ modApproxWithFreshSupport ∧ modApproxTransferByDisagreement ∧ modApproxRenaming ∧
      modApproxSurjectiveAdditiveMap ∧ modApproxCoordinateUpdate ∧
  modApproxCoordinateUpdateInverse ∧ modApproxDifferenceEntropyBound ∧ disagreementSymmetry ∧ disagreementTriangle ∧
      ModularApproximationMonotonicity ∧ modApproxRestriction ∧ profileErrorMonotonicity ∧ profileCoordinateShear ∧
      commonProfileRenamingCoupling

end ArithmeticCore.E
