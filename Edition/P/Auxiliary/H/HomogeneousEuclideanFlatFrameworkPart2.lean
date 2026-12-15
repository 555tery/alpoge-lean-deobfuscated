/- Reading edition
Defines homogeneous flats on the Euclidean plane, an angular support integral and modular
tensor approximation conditions, then packages minimality and a quantitative Liouville
bound.
-/

module

public import P.Auxiliary.T.TensorRestrictionValuationFramework

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V : Type} {X : V → Type}

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

structure Flat extends TensorValuation EuclideanPlane where
  distEq : ∀ p q, toTensorValuation.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def PositivelyHomogeneous : Prop := ∀ (x : LabeledTensor EuclideanPlane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def halfSupportIntegral {V : Type} [Fintype V] (y : V → EuclideanPlane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def RealizableByFlat (O : GrowthClass) : Prop := ∃ F : Flat, F.AsympMonotone O

abbrev DistinguishedFlatExists : Prop := RealizableByFlat GrowthClass.allFunctions

def Flat.ModularTensorApproximation (F : Flat) (x : LabeledTensor EuclideanPlane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, scale2 m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (mkLabeled (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(scale2 m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure MinimalFlatLiouvilleData where
  K : Set Flat
  closed : IsClosed K
  of_le_const_level : ∀ G ∈ K, G.PositivelyHomogeneous
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.ImportedBelow F.toTensorValuation → G = F
  liouville : ∀ (L : List (LabeledTensor EuclideanPlane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : LabeledTensor EuclideanPlane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.supportLogLe N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.ModularTensorApproximation x S s H (C * N) → v - κ * N ≤ max s 0

end AuxiliaryTheory
