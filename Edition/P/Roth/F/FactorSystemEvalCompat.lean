/- Reading edition
Proves that evaluating a renamed binary Witt polynomial on the factor-system integer Witt
point agrees with direct evaluation at the binary point.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents

@[expose] public section

namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem factor_system_eval_compat : FactorSystemEvalCompat := by
  intro p _ n r F x y A
  rw [renameBinaryToFactorSystem, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, integerWittPoint]
  have h : factorSystemPoint r F x y (binaryVarEmbedding (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, hEq⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (PrimeCoordinates.PrimeFieldClosure p)).coeff v.1.2) h

end ArithmeticCore.Roth2
