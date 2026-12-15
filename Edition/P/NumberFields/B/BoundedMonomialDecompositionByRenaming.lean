/- Reading edition
Transfers a bounded monomial decomposition from squarefree form variables to the larger
witness index set by commuting variable renaming with polynomial evaluation.
-/

import P.NumberFields.F.FirstStageAndNumeratorConditions
import P.Arithmetic.S.SwappedFormCancellationIdentity

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open MvPolynomial ArithmeticCore.NumberFields.CoordDual

namespace BoundedMonomialDecomposition

theorem rename_aeval {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem constraint_embedding_first (r : ℕ) : embedSquarefreeConstraint r Gadget.Constraint.denominatorVar = Constraint.denominatorVar := rfl

theorem constraint_embedding_second (r : ℕ) : embedSquarefreeConstraint r Gadget.Constraint.numeratorVar = Constraint.numeratorVar := rfl

theorem constraint_embedding_bezout_first (r : ℕ) : embedSquarefreeConstraint r Gadget.Constraint.bezoutFirst = Constraint.bezoutFirst := rfl

theorem constraint_embedding_bezout_second (r : ℕ) : embedSquarefreeConstraint r Gadget.Constraint.bezoutSecond = Constraint.bezoutSecond := rfl

end BoundedMonomialDecomposition

open BoundedMonomialDecomposition in
theorem bounded_monomial_decomposition2 : BoundedMonomialDecomposition := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    ArithmeticCore.Gadget.MonicPolynomialData.bounded_monomial_decomposition K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => embedSquarefreeConstraint r y.1) Q₁, rename (fun y => embedSquarefreeConstraint r y.1) Q₂,
    rename (fun y => embedSquarefreeConstraint r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : Gadget.Constraint r × Fin 1 => embedSquarefreeConstraint r y.1)) hQ
  simp only [ArithmeticCore.Gadget.MonicPolynomialData.evalCopyForm, ArithmeticCore.Gadget.MonicPolynomialData.copiedBezoutRelation, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, rename_aeval, constraint_embedding_first, constraint_embedding_second, constraint_embedding_bezout_first,
    constraint_embedding_bezout_second] at hR
  have hRenameEq : (fun i => rename (fun y : Gadget.Constraint r × Fin 1 => embedSquarefreeConstraint r y.1)
      (![X (Gadget.Constraint.denominatorVar, 0), X (Gadget.Constraint.numeratorVar, 0)] i)) =
      ![(X Constraint.denominatorVar : MvPolynomial (Constraint r) K), X Constraint.numeratorVar] := by
    funext i
    fin_cases i <;> simp [constraint_embedding_first, constraint_embedding_second]
  rw [hRenameEq] at hR
  exact hR

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
