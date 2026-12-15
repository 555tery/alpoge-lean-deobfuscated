/- Reading edition
Proves that evaluating after Witt polynomial substitution agrees with substituting
evaluated polynomials by comparing their truncations through the required depths.
-/

import P.NumberFields.W.WittPolynomialSubstitutionPropertiesPart2

noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace Statement3

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_map_ev_eval_eq {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : CoordPolynomial K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : CoordPolynomial K (fun _ : Fin d => n) →+* K)
        (wittVariables p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval_congr {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end Statement3

open Statement3 in
theorem eval_compose_compatible_holds : EvalComposeCompatible := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_map_ev_eval_eq]
    exact truncate_eval_congr (fun i => truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff, CoordinateFamily.map,
    WittVector.map_coeff, composedWittFamily, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff, map_pow, hj]

end ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
