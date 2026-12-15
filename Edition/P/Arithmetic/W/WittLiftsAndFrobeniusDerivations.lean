/- Reading edition
Shows that differences of second Witt coordinates are Frobenius derivations and uses
shifts by derivations to normalize lifts and establish uniqueness.
-/

module
public import P.Arithmetic.W.WittBivariateEvaluationCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittTwo p k) A]

structure IsFrobeniusDerivation (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : WittTwo p k, D (algebraMap (WittTwo p k) A l) = 0

@[ext] structure CompatibleReductionLift (red : A →+* K) where
  hom : A →+* WittTwo p K
  homRed : ∀ u, firstCoeff (hom u) = red u
  homAlgebraMap : ∀ l : WittTwo p k, hom (algebraMap (WittTwo p k) A l) = mapLattice (algebraMap k K) l

variable (K A) in
structure WittCurveModel where
  red : A →+* K
  coord : A
  red_algebraMap : ∀ l : WittTwo p k, red (algebraMap (WittTwo p k) A l) = algebraMap k K (firstCoeff l)
  isUnitOfRedNeZero : ∀ u, red u ≠ 0 → IsUnit u
  derivZeroOfCoordZero : ∀ D, IsFrobeniusDerivation p k red D → D coord = 0 → ∀ u, D u = 0
  liftExists3 : Nonempty (CompatibleReductionLift p k red)

variable {p k}

namespace CompatibleReductionLift
variable {red : A →+* K}

def secondCoordinate (φ : CompatibleReductionLift p k red) (u : A) : K := secondCoeff (φ.hom u)

theorem second_coord_add (φ : CompatibleReductionLift p k red) (u v : A) :
    φ.secondCoordinate (u + v) = φ.secondCoordinate u + φ.secondCoordinate v + signedWittAddCorrection p (red u) (red v) := by
  simp only [secondCoordinate, map_add, secondCoeff_add, homRed]

theorem second_coord_mul [CharP K p] (φ : CompatibleReductionLift p k red) (u v : A) :
    φ.secondCoordinate (u * v) = red u ^ p * φ.secondCoordinate v + red v ^ p * φ.secondCoordinate u := by
  simp only [secondCoordinate, map_mul, secondCoeff_mul_charP, homRed]

theorem second_coord_algebraMap (φ : CompatibleReductionLift p k red) (l : WittTwo p k) :
    φ.secondCoordinate (algebraMap (WittTwo p k) A l) = algebraMap k K (secondCoeff l) := by
  simp only [secondCoordinate, homAlgebraMap, secondCoeff_map]

theorem hom_aevalAeval (φ : CompatibleReductionLift p k red) (x y : A) (Q : (WittTwo p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (mapWittCoeffs (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (WittTwo p k)[X][Y] →ₐ[WittTwo p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (mapLattice (algebraMap k K)))) := by
    ext c <;> simp [φ.homAlgebraMap]
  exact congr($h Q)

theorem sub_isFrobeniusDerivation [CharP K p] (φ φ' : CompatibleReductionLift p k red) :
    IsFrobeniusDerivation p k red fun u => φ'.secondCoordinate u - φ.secondCoordinate u where
  map_add u v := by simp only [second_coord_add]; ring
  map_mul u v := by simp only [second_coord_mul]; ring
  map_algebraMap l := by simp only [second_coord_algebraMap, sub_self]

end CompatibleReductionLift

namespace WittCurveModel
variable (M : WittCurveModel p k K A)

abbrev Lift : Type := CompatibleReductionLift p k M.red

abbrev base_proof : K := M.red M.coord

theorem red_aevalAeval (x y : A) (Q : (WittTwo p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (reduceCoeffs2 Q) := by
  have h : M.red.comp (aevalAeval x y : (WittTwo p k)[X][Y] →ₐ[WittTwo p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom firstCoeff)) := by
    ext c <;> simp [M.red_algebraMap]
  exact congr($h Q)

theorem red_aeval_eq_aeval_map_first_coeff (x : A) (Q : (WittTwo p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map firstCoeff) := by
  have h : M.red.comp (algebraMap (WittTwo p k) A) = (algebraMap k K).comp firstCoeff :=
    RingHom.ext M.red_algebraMap
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem red_ring_inverse (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.isUnitOfRedNeZero u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem derivation_pow_isFrobeniusDerivation : IsFrobeniusDerivation p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.red_algebraMap, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + verschiebung2 (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, verschiebung_mul_verschiebung, add_zero, mul_verschiebung,
          mul_comm (verschiebung2 _) (φ.hom v), mul_verschiebung, φ.homRed, φ.homRed, add_assoc, ← verschiebung_add]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, verschiebung_add]
        abel }
  homRed u := by simp [φ.homRed]
  homAlgebraMap l := by
    simp [M.red_algebraMap, φ.homAlgebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

theorem second_coord_shift (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).secondCoordinate u = φ.secondCoordinate u + ξ * d (M.red u) ^ p :=
  secondCoeff_add_verschiebung _ _

variable {d}

theorem exists_lift_second_coord_zero {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.secondCoordinate u = 0 := by
  obtain ⟨φ⟩ := M.liftExists3
  refine ⟨M.shift d φ (-φ.secondCoordinate u / d (M.red u) ^ p), ?_⟩
  rw [second_coord_shift, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.base_proof = 1)
include hd

theorem frobenius_derivation_eq_coord_mul {D : A → K} (hD : IsFrobeniusDerivation p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : IsFrobeniusDerivation p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.derivation_pow_isFrobeniusDerivation d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.base_proof from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.derivZeroOfCoordZero _ hE h0 u)

theorem second_coord_sub_eq_coord_factor (φ φ' : M.Lift) (u : A) :
    φ'.secondCoordinate u - φ.secondCoordinate u = d (M.red u) ^ p * (φ'.secondCoordinate M.coord - φ.secondCoordinate M.coord) :=
  M.frobenius_derivation_eq_coord_mul hd (φ.sub_isFrobeniusDerivation φ') u

theorem lift_ext_of_second_coord_eq {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.secondCoordinate u = φ'.secondCoordinate u) :
    φ = φ' := by
  have hc : φ'.secondCoordinate M.coord - φ.secondCoordinate M.coord = 0 := by
    have := M.second_coord_sub_eq_coord_factor hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine CompatibleReductionLift.ext (RingHom.ext fun v => ext_coeffs (by rw [φ.homRed, φ'.homRed]) ?_)
  have := M.second_coord_sub_eq_coord_factor hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end WittCurveModel
end ArithmeticCore.FrobeniusProjectiveFiltration
