/- Reading edition
Establishes a property of the corrected differential associated with a Frobenius lift and
expresses it through a coordinate whose derivative equals one.
-/

module
public import P.Arithmetic.W.WittLiftsAndFrobeniusDerivations
public import P.Arithmetic.W.WittAdditionCarryDifferentiation

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.WittCurveModel
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A] [CharP K p] (M : WittCurveModel p k K A) (d : Derivation k K K)

theorem frobenius_lift_differential_property (φ : M.Lift) :
    IsFrobeniusDerivation p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.secondCoordinate u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hDeg5 : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hPowBound8 : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.second_coord_add, map_add, derivation_wittCarry]
    ring
  · rw [φ.second_coord_mul, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      hDeg5, hDeg5, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← hPowBound8 (M.red u), ← hPowBound8 (M.red v)]
    ring
  · rw [φ.second_coord_algebraMap, M.red_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem red_pow_mul_d_add_d_lift (hd : d M.base_proof = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.secondCoordinate u) =
      d (M.red u) ^ p * (M.base_proof ^ (p - 1) + d (φ.secondCoordinate M.coord)) := by
  have h := M.frobenius_derivation_eq_coord_mul hd (M.frobenius_lift_differential_property d φ) u
  simp only [WittCurveModel.base_proof] at hd ⊢
  rw [h, hd, mul_one]

end ArithmeticCore.FrobeniusProjectiveFiltration.WittCurveModel
