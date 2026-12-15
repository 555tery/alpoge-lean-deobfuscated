/- Reading edition
Formulates compatibility conditions for Witt null spaces, weights, evaluations and
Frobenius powers, together with a criterion for descending vanishing from an extended
system.
-/

import P.NumberFields.F.FactorExtensionRelationDefinitionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def NullSpaceMapCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : CoordPolynomial K (fun _ : ν => n) →ₐ[K] CoordPolynomial K (fun _ : ν' =>
        n)) (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ν => n))
    (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial K fun _ : ν => n) (U' : ℕ → φ → CoordPolynomial K fun _ : ν' => n),
    (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weightAtMost p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ν' => n) K 1 k' ⊓ weightAtMost p (fun _ : ν' => n) K τ' (γ' j)) →
    (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ relationSpace p K n k' r') * weightAtMost p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def WeightReindexingBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weightAtMost p (fun _ : ι => n) K ω γ).map (reindexWittCoordinates K n f).toLinearMap ≤ weightAtMost p (fun _ : ι' =>
        n) K ω' (c * γ) ∧
    (weightAtLeast p (fun _ : ι => n) K ω γ).map (reindexWittCoordinates K n f).toLinearMap ≤ weightAtLeast p (fun _ :
        ι' => n) K ω' (c * γ)

def WittCoordinateEvaluationReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : CoordinateFamily p ι' S) (G : CoordPolynomial K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (reindexWittCoordinates K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def FrobeniusLiftReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    reindexWittCoordinates K n f (wittFrobeniusSubstitution p (fun _ : ι => n) K (X l)) =
        wittFrobeniusSubstitution p (fun _ : ι' => n) K (X (f l))

def WittEvaluationReindexing2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (ResidueClosureWittVectors p)),
    eval₂ (WittVector.map C) (wittVariables p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p)) (rename f P) =
      WittVector.map (reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f).toRingHom
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) P)

def RelationSpaceReindexing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (r' : CoordinateFamily p κ' (CoordPolynomial K fun _ :
        ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (reindexWittCoordinates K n f).toRingHom (r i)) →
    (relationSpace p K n k r).map (reindexWittCoordinates K n f).toLinearMap ≤ relationSpace p K n k' r'

def FactorRelationPowerTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : CoordinateFamily p κ (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    (m : ResidueClosureWittVectors p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (wittVariables p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p)) (C m * X a - X b * X c) →
    Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ν =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (X a) ^ g} *
        weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ≤
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ν =>
          n) (PrimeCoordinates.PrimeFieldClosure p) (X b) ^ g} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' r) * weightAtMost p (fun _ : ν =>
            n) (PrimeCoordinates.PrimeFieldClosure p) 1 k'

def FactorExtensionVanishingDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ →
      MvPolynomial ι (ResidueClosureWittVectors p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → ResidueClosureWittVectors p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    vanishesOnWittNullSpace p n s k' (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g
        (extendedWeight2 τ) (fun j => γ j / 2) →
    vanishesOnWittNullSpace p n s k z ρ u g τ γ

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
