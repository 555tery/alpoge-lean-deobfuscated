/- Reading edition
Computes zeroth Witt coordinates at integer points and proves nonvanishing of the
evaluated Frobenius lift power when p does not divide xy.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem eval_witt_variable_zero_at_integer (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ)
    (l : ι) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z)
      ((wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0) =
          (z l : PrimeCoordinates.PrimeFieldClosure p) := by
  have hu : (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : CoordIndex (fun _ : ι => n)) := by
    simp only [wittVariables, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans
      (map_intCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) (z l))

theorem eval_product_frobenius_power_ne_zero : frobeniusEvalNonzeroStatement := by
  intro p _ n H F x y hn hxy
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  rw [map_pow, map_mul, wittFrobeniusSubstitution, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    eval_witt_variable_zero_at_integer p n hn, eval_witt_variable_zero_at_integer p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (graphPoint F x y 0 : PrimeCoordinates.PrimeFieldClosure p) * (graphPoint F x y 1 : PrimeCoordinates.PrimeFieldClosure p) =
      ((x * y : ℤ) : PrimeCoordinates.PrimeFieldClosure p) := by
    simp [graphPoint]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p (x * y)).1 h0)

end ArithBounds.RothTheorem2
