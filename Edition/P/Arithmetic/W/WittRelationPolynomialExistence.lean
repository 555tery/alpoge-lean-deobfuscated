/- Reading edition
Shows each Witt relation is the evaluation of an explicit polynomial den·X − num whose
total degree is at most one more than the input degree bound.
-/

module
public import P.Arithmetic.T.TaylorSpanAndHomogeneousAnnihilator

@[expose] public section

namespace ArithmeticCore.UniformSelection.IsSplitGadget
open MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

theorem relation_witt_polynomial_degree_bound : RelationWittPolynomialDegreeBound := by
  intro p _ K _ _ n α β _ _ den num c hden hnum
  refine ⟨fun l => rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l), fun l => ?_, fun l => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inl : α → α ⊕ β) den).trans hden
      have h2 : (X (Sum.inr l) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ 1 :=
        (totalDegree_X _).le
      omega
    · exact (totalDegree_rename_le (Sum.inl : α → α ⊕ β) (num l)).trans ((hnum l).trans (Nat.le_succ c))
  · simp only [rel, evalWittPolynomial, map_sub, map_mul, coe_eval₂Hom, eval₂_rename, eval₂_X]
    rfl

end ArithmeticCore.UniformSelection.IsSplitGadget
