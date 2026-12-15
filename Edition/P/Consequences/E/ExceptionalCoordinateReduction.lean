/- Reading edition
Bounds iterated partial derivatives of integer polynomials and uses an exceptional
relation among free coordinates to derive the next regular system reduction.
-/

module
public import P.AdditionalResults.P.PublicDependencyExport
public import P.Vojta.C.CutOutInWeightViaDerivatives
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta

namespace RegularSystemStep

theorem bounded_iterated_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (l : List σ) :
    Bounded2 (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := PolynomialBoundProperties.bounded_pderiv ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end RegularSystemStep

open RegularSystemStep in
theorem regular_system_step_of_exceptional : RegularSystemStep := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, hLJ⟩ := ArithmeticCore.V.Vojta.QuantitativeMatrixDescent.cut2 Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, hLJ⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine PolynomialBoundProperties.bounded_rename25 (PolynomialBoundProperties.polynomial_bound_mono ?_ (bounded_iterated_pderiv hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact PolynomialBoundProperties.polynomial_bound_mono hg (hH i)

end ArithmeticResults.RelativeHeightBounds
