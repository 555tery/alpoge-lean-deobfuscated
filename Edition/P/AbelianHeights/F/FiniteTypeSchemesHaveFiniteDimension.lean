/- Reading edition
States that a quasi-compact scheme locally of finite type over a Noetherian ring of
dimension at most one has finite topological Krull dimension.
-/

module
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.MultiplicationPeriodicPoints
open AlgebraicGeometry

def FiniteTypeKrullDimFinite : Prop := ∀ (X : Scheme.{0}) (R : Type) [CommRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
  (h : X ⟶ Spec (.of R)), LocallyOfFiniteType h → CompactSpace X → topologicalKrullDim X < ⊤

end ArithmeticCore.AbelianHeights2.Semistable2.MultiplicationPeriodicPoints
