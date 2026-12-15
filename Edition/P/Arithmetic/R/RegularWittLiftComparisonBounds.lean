/- Reading edition
Characterizes changes preserving regularity of Witt lifts under a local differential
witness and derives regularity criteria from vanishing second coordinates and valuation
bounds.
-/

module
public import P.Arithmetic.R.RegularWittLiftsAndLocalFunctions
public import P.Arithmetic.F.FrobeniusLiftDifferentialIdentity
public import P.Arithmetic.L.LocalDerivativeValuationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open coordinateData.V FunctionFields Polynomial WittTwo
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] [IsAlgClosed k] [hasGraphSizeBound k K]

private theorem le_of_mul_le_mul_left_nonzero {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem le_exp_neg_mul_of_exp_mul_le {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace WittCurveModel
variable {M : WittCurveModel p k K A} {E : α → A} {P : Place2 k K} (hx : IsSeparatingElement k M.base_proof) {φ ψ : M.Lift}
include hx

theorem IsLocallyBoundedLift.regular_of_coord_difference_bound (hφ : M.IsLocallyBoundedLift E P φ)
    (h : P.1 (ψ.secondCoordinate M.coord - φ.secondCoordinate M.coord) ≤ WithZero.exp (-(p * differentialDivisor k M.base_proof P))) :
    M.IsLocallyBoundedLift E P ψ := by
  intro b hb a
  have hd := derivative_self hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.red_ring_inverse, map_mul, map_inv₀]
    have hNonneg6 : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ hNonneg6
  have hD := valuation_deriv_le_of_integral hx P hr
  have hsub := M.second_coord_sub_eq_coord_factor hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (differentialDivisor k M.base_proof P) ^ p * WithZero.exp (-(p * differentialDivisor k M.base_proof P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem IsLocallyBoundedLift.scheme_sub_le_sum_pair (hc : M.HasLocalDifferentialWitness E P) (hφ : M.IsLocallyBoundedLift E P φ) (hψ : M.IsLocallyBoundedLift E P ψ) :
    P.1 (ψ.secondCoordinate M.coord - φ.secondCoordinate M.coord) ≤ WithZero.exp (-(p * differentialDivisor k M.base_proof P)) := by
  obtain ⟨z, hz, hzDist⟩ := hc
  have hd := derivative_self hx
  have h1 := ((mem_regularSubalgebra_iff2.1 hz) φ hφ).2
  have h2 := ((mem_regularSubalgebra_iff2.1 hz) ψ hψ).2
  have hle : P.1 (ψ.secondCoordinate z - φ.secondCoordinate z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.second_coord_sub_eq_coord_factor hd φ ψ z, map_mul, map_pow, hzDist, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (le_exp_neg_mul_of_exp_mul_le hle).trans_eq (mul_one _)

theorem IsLocallyBoundedLift.regular_of_vanishing_and_bound (hφ : M.IsLocallyBoundedLift E P φ) {u : A} (hu : derivativeWrt k M.base_proof (M.red u) ≠ 0)
    (h : P.1 (φ.secondCoordinate u) ≤ P.1 (derivativeWrt k M.base_proof (M.red u)) ^ p * WithZero.exp (-(p * differentialDivisor k M.base_proof P)))
    (hψ : ψ.secondCoordinate u = 0) : M.IsLocallyBoundedLift E P ψ := by
  refine IsLocallyBoundedLift.regular_of_coord_difference_bound hx hφ ?_
  have hd := derivative_self hx
  have hsub := M.second_coord_sub_eq_coord_factor hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (derivativeWrt k M.base_proof (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact le_of_mul_le_mul_left_nonzero hD h

theorem IsLocallyBoundedLift.regular_of_vanishing_on_witness (hφ : M.IsLocallyBoundedLift E P φ) {u : A} (hu : u ∈ M.regularSubalgebra2 E P)
    (h : P.1 (derivativeWrt k M.base_proof (M.red u)) = WithZero.exp (differentialDivisor k M.base_proof P)) (hψ : ψ.secondCoordinate u = 0) :
    M.IsLocallyBoundedLift E P ψ := by
  refine IsLocallyBoundedLift.regular_of_vanishing_and_bound hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((mem_regularSubalgebra_iff2.1 hu) φ hφ).2

theorem IsLocallyBoundedLift.valuation_differential_expression_le (hc : M.HasLocalDifferentialWitness E P) (hφ : M.IsLocallyBoundedLift E P φ) :
    P.1 (M.base_proof ^ (p - 1) + derivativeWrt k M.base_proof (φ.secondCoordinate M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * differentialDivisor k M.base_proof P) := by
  obtain ⟨z, hz, hzDist⟩ := hc
  have hd := derivative_self hx
  obtain ⟨hZero, hLt⟩ := (mem_regularSubalgebra_iff2.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * derivativeWrt k M.base_proof (M.red z) + derivativeWrt k M.base_proof (φ.secondCoordinate z)) ≤
      WithZero.exp (differentialDivisor k M.base_proof P) := by
    refine Valuation.map_add_le _ ?_ (valuation_deriv_le_of_integral hx P hLt)
    rw [map_mul, map_pow, hzDist]
    exact mul_le_of_le_one_left' (pow_le_one' hZero _)
  rw [M.red_pow_mul_d_add_d_lift _ hd φ z, map_mul, map_pow, hzDist, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (le_exp_neg_mul_of_exp_mul_le hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end WittCurveModel
end ArithmeticCore.FrobeniusProjectiveFiltration
