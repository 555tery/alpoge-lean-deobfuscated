/- Reading edition
Defines directional projections and planar support functions, then integrates the support
function over a full circle and each semicircle with a factor of one half.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFrameworkPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} [Fintype V]

def directionalProjection (θ : ℝ) (p : EuclideanPlane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def supportFunction (K : Set EuclideanPlane) (θ : ℝ) : ℝ := sSup (directionalProjection θ '' K)

def halfSupportIntegral2 (K : Set EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, supportFunction K θ) / 2

def upperHalfSupportIntegral (y : V → EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, supportFunction (Set.range y) θ) / 2

def lowerHalfSupportIntegral (y : V → EuclideanPlane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, supportFunction (Set.range y) θ) / 2

end AuxiliaryTheory.PlanarValuation
