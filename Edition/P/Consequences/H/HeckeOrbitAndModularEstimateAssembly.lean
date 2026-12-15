/- Reading edition
Combines orbit and ramification properties of j with weighted norm, lift count, Hecke
height, divisor sum and logarithmic growth estimates to obtain the stated bound.
-/

module
public import P.Consequences.A.AuxiliaryDataForPrimesFromThirtySeven
public import P.Consequences.A.AuxiliaryVanishingOrderOverFiftyThousand
public import P.Consequences.C.CompatibleMatrixSumsAndNonvanishing
public import P.Consequences.A.AuxiliaryFormSizeBound

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem global_bound_of_hecke_orbit_data (hF : MatrixFourierIdentities) (hIndexJ : jSurjectiveOrbits) (hO :
    jRamificationOrder) (hSt : stabilizerCard)
    (hI : WeightedNormProductBound) (hL : BoundedLiftCountLowerBound)
    (hH : HeckeOrbitHeightSumBound) (hD : WeightedDivisorSumBound) (hS : jLogGrowth) : PeriodCopiesToGoodApprox := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.exists_auxiliary_data3 hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      base12 := h.base12
      level := h.level
      tensor := h.tensor
      twist := h.twist
      center_equivariant := h.center_equivariant
      cusp_of_orders_11223 := h.cusp_of_orders_11223
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.ne_zero_of_supported_compatible_matrices hF hIndexJ hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size hIndexJ hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end ArithmeticResults
