/- Reading edition
Defines coefficient transport and the second coordinate polynomial for length-two Witt
vectors, then computes evaluation coordinates using the reduced polynomial and its
derivative.
-/

module
public import P.Arithmetic.W.WittTwoCoefficientSubringsAndRoots

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def reduceCoeffs2 (Q : (WittTwo p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom firstCoeff)

def mapWittCoeffs (f : R →+* S) (Q : (WittTwo p R)[X][Y]) : (WittTwo p S)[X][Y] := Q.map (mapRingHom (mapLattice f))

def secondCoordPolynomial (Q : (WittTwo p R)[X][Y]) : R[X][Y] :=
  secondCoeff ((mapWittCoeffs ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (teichmuller2 (C X)) (teichmuller2 Y))

theorem reduce_coeffs_derivative (Q : (WittTwo p R)[X][Y]) : reduceCoeffs2 (derivative Q) = derivative (reduceCoeffs2 Q) := by
  exact (derivative_map Q _).symm

theorem map_witt_coeffs_derivative (f : R →+* S) (Q : (WittTwo p R)[X][Y]) :
    mapWittCoeffs f (derivative Q) = derivative (mapWittCoeffs f Q) := by
  exact (derivative_map Q _).symm

theorem reduce_coeffs_monic {Q : (WittTwo p R)[X][Y]} (hQ : Q.Monic) : (reduceCoeffs2 Q).Monic := hQ.map _

theorem reduce_map_witt_coeffs (f : R →+* S) (Q : (WittTwo p R)[X][Y]) :
    reduceCoeffs2 (mapWittCoeffs f Q) = (reduceCoeffs2 Q).map (mapRingHom f) := by
  simp only [reduceCoeffs2, mapWittCoeffs, map_map, mapRingHom_comp, firstCoeff_comp_map]

theorem map_witt_coeffs_comp {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (WittTwo p R)[X][Y]) :
    mapWittCoeffs g (mapWittCoeffs f Q) = mapWittCoeffs (g.comp f) Q := by
  simp only [mapWittCoeffs, map_map, mapRingHom_comp, map_comp_map]

theorem map_witt_eval_eval (f : R →+* S) (Q : (WittTwo p R)[X][Y]) (x y : WittTwo p R) :
    mapLattice f (Q.evalEval x y) = (mapWittCoeffs f Q).evalEval (mapLattice f x) (mapLattice f y) := by
  exact (map_mapRingHom_evalEval (mapLattice f) Q x y).symm

theorem second_coord_polynomial_map (f : R →+* S) (Q : (WittTwo p R)[X][Y]) :
    secondCoordPolynomial (mapWittCoeffs f Q) = (secondCoordPolynomial Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := map_witt_eval_eval (p := p) (mapRingHom (mapRingHom f)) (mapWittCoeffs ((C : R[X] →+* R[X][Y]).comp C) Q)
    (teichmuller2 (C X)) (teichmuller2 Y)
  simp only [map_teichmuller2, coe_mapRingHom, map_C, map_X] at key
  rw [secondCoordPolynomial, secondCoordPolynomial, map_witt_coeffs_comp, h, ← map_witt_coeffs_comp, ← key,
      secondCoeff_map, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem aeval_aeval_eq_map_eval_eval (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem first_coord_eval_eval (Q : (WittTwo p R)[X][Y]) (x y : WittTwo p S) :
    firstCoeff ((mapWittCoeffs (algebraMap R S) Q).evalEval x y) =
      aevalAeval (firstCoeff x) (firstCoeff y) (reduceCoeffs2 Q) := by
  rw [aeval_aeval_eq_map_eval_eval, ← reduce_map_witt_coeffs, reduceCoeffs2, map_mapRingHom_evalEval]

theorem second_coord_eval_teichmuller (Q : (WittTwo p R)[X][Y]) (x y : S) :
    secondCoeff ((mapWittCoeffs (algebraMap R S) Q).evalEval (teichmuller2 x) (teichmuller2 y)) =
        aevalAeval x y (secondCoordPolynomial Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := map_witt_eval_eval (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (mapWittCoeffs ((C : R[X] →+* R[X][Y]).comp C) Q) (teichmuller2 (C X)) (teichmuller2 Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [map_teichmuller2, map_teichmuller2, hx, hy] at key
  rw [secondCoordPolynomial, ← h, ← map_witt_coeffs_comp, ← key, secondCoeff_map]
  rfl

theorem second_coord_eval_teichmuller_left [CharP S p] (Q : (WittTwo p R)[X][Y]) (x : S) (y : WittTwo p S) :
    secondCoeff ((mapWittCoeffs (algebraMap R S) Q).evalEval (teichmuller2 x) y) = aevalAeval x (firstCoeff y) (secondCoordPolynomial Q) +
      aevalAeval x (firstCoeff y) (derivative (reduceCoeffs2 Q)) ^ p * secondCoeff y := by
  conv_lhs => rw [← teichmuller_add_verschiebung y, ← map_evalRingHom_eval, eval_add_verschiebung, secondCoeff_add_verschiebung,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← map_witt_coeffs_derivative,
    second_coord_eval_teichmuller, first_coord_eval_eval]
  simp only [firstCoeff_teichmuller, reduce_coeffs_derivative]

end ArithmeticCore.FrobeniusProjectiveFiltration
