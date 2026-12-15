/- Reading edition
Combines degree estimates for the renamed homogeneous form and weighted factor products to
bound every relation polynomial’s total degree by q + r⁴ + K′ + 1.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory MvPolynomial
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace ConstraintPolynomialDegreeBound

variable {R : Type} [CommRing R]

theorem constraint_form_eq_rename (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    constraintForm R r G = rename ![Constraint.denominatorVar, Constraint.numeratorVar] G := by
  rw [constraintForm, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem homogeneous_eval_total_degree_le {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (constraintForm R r G).totalDegree ≤ q := by
  rw [constraint_form_eq_rename]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem sum_log_groups_mul_ex_le {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem weighted_factor_product_homogeneous (r : ℕ) : (weightedFactorProduct R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem reduced_factor_product_homogeneous (r : ℕ) : (auxMonomialProduct R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem totalDegree_X_mul_X_le_two {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end ConstraintPolynomialDegreeBound

open ConstraintPolynomialDegreeBound in
theorem algebraic_dependence_degree : ConstraintPolynomialDegreeBound := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := homogeneous_eval_total_degree_le r hG
  have hS := sum_log_groups_mul_ex_le hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hSuccLeFourthPowSucc : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * constraintForm R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X Constraint.beta ^ r * X Constraint.normalize_with_positions : MvPolynomial (Constraint r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow Constraint.beta r).mul (isHomogeneous_X R Constraint.normalize_with_positions)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * constraintForm R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (weightedFactorProduct R r * X Constraint.combined_hypotheses).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((weighted_factor_product_homogeneous r).mul (isHomogeneous_X R Constraint.combined_hypotheses)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((totalDegree_X_mul_X_le_two _ _).trans (by omega))
  ·
    have hL : (X Constraint.lead : MvPolynomial (Constraint r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R Constraint.lead).totalDegree_le
    have hP : (X Constraint.denominatorVar ^ K' * auxMonomialProduct R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow Constraint.denominatorVar K').mul (reduced_factor_product_homogeneous r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le_two _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le_two _ _).trans (by omega)

end ArithmeticCore.Gadget
