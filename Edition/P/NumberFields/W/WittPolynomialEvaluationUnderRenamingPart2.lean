/- Reading edition
Proves by polynomial induction that evaluating a renamed polynomial at Witt variables
agrees with mapping its original evaluation along the coordinate reindexing.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace EvalHom

theorem map_ev_wittVariables (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (reindexWittCoordinates K n f).toRingHom (wittVariables p (fun _ : ι => n) K l) = wittVariables p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · simp only [reindexWittCoordinates, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_map_rename_map_const (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (reindexWittCoordinates K n f).toRingHom (WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) a) =
      WittVector.map (C : K →+* CoordPolynomial K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, reindexWittCoordinates]

end EvalHom

theorem eval_witt_variables_rename : WittEvaluationReindexing2 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, EvalHom.witt_map_rename_map_const]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, EvalHom.map_ev_wittVariables]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
