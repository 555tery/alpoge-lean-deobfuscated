/- Reading edition
Shows that coefficient maps preserve the constituent polynomials of the five relations and
identifies their Witt evaluations with the difference chart relation family.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

namespace WittRelationEvaluationIdentity

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem map_homogeneous_eval (G : MvPolynomial (Fin 2) R) :
    map f (constraintForm R r G) = constraintForm S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [constraintForm]
  | add P Q hP hQ => simp only [constraintForm, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [constraintForm, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem map_weighted_factor_product : map f (weightedFactorProduct R r) = weightedFactorProduct S r := by
  simp [weightedFactorProduct, map_prod]

theorem map_reduced_factor_product : map f (auxMonomialProduct R r) = auxMonomialProduct S r := by
  simp [auxMonomialProduct, map_prod]

theorem map_constraint_polynomial (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (constraintPolynomial R r K' G s₀ n₀ M j) = constraintPolynomial S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [constraintPolynomial, map_homogeneous_eval, map_weighted_factor_product, map_reduced_factor_product]

end WittRelationEvaluationIdentity

theorem witt_relation_evaluation_identity : WittRelationEvaluationIdentity := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L hEvalEq6 hconst
  funext x
  rw [wittRelationFamily3, WittSplittingData.differenceChartEquations, ← MvPolynomial.eval₂_map, WittRelationEvaluationIdentity.map_constraint_polynomial, hEvalEq6, hconst]
  simp

end ArithmeticCore.Gadget
