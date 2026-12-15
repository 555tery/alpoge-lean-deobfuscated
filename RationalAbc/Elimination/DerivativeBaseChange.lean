import RationalAbc.Auxiliary.Calculus
import Mathlib

/-!
# Naturality of Witt coefficient derivatives

Project 11, P.M44118:91–106, 142–155, 233–240.
Original mathematics: Alpöge–Anonymous–Claude.
Translate the original evaluation/coefficient argument, keeping the
arbitrary ring homomorphism and the order of its arguments. The identity
is not restricted to extensions of fields.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
  {K : Type} [CommRing K] {S : Type} [CommRing S] [Algebra K S]

-- Project 11 · P.M44118 · lines 91–98
private theorem mapFamily_variables_of_map_X {A B : Type} [CommRing A] [CommRing B]
    (f : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep)
    (hf : ∀ v, f (X v) = X v) :
    mapFamily (p := p) f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [mapFamily, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj, hf]
  · simp [wittVariables, hj]

omit [Fact p.Prime] in
-- Project 11 · P.M44118 · lines 101–106
private theorem evalWitt_variables_map (Q : WittCoordinatePolynomial K dep) :
    evalWitt K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : evalWitt K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

-- Project 11 · P.M44118 · lines 142–155
private theorem coeff_evalWitt_add_variables (x : WittFamily p ι S)
    (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    (evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x +
      wittVariables p dep S) Q).coeff I = evalWitt K dep x (wittDerivative p K I Q) := by
  have h : mapAlgHom (evalWitt K dep x) (expandAtSum p dep K Q) =
      evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x +
        wittVariables p dep S) Q := by
    rw [expandAtSum, map_evalWitt, mapFamily_add, mapFamily_comp,
      mapFamily_variables_of_map_X (A := WittCoordinatePolynomial K dep) (B := S) _
        (fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X])]
    refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [mapFamily, mapFamily, WittVector.map_coeff, WittVector.map_coeff, Coord.coeff_lt_depth hj]
    exact (map_C _ _).trans (congrArg C (evalWitt_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

-- Project 11 · P.M44118 · lines 233–240
theorem derivative_map_ringHom {A : Type} [CommRing A] (f : K →+* A)
    (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p A I (MvPolynomial.map f Q) = MvPolynomial.map f (wittDerivative p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := coeff_evalWitt_add_variables (wittVariables p dep A) I Q
  rw [evalWitt_variables_map] at h
  refine Eq.trans ?_ h
  rw [wittDerivative_eq_coeff, expandAtSum, evalWitt, evalWitt]
  exact congrArg (fun G : WittCoordinatePolynomial (WittCoordinatePolynomial A dep) dep => G.coeff I)
    (aeval_map_algebraMap A _ Q)

end RationalAbcReading.Elimination
