/- Reading edition
Proves that the p^(n−1) power of each relation's zeroth Witt coefficient lies in the
relation space, via a weight computation for a single zeroth-coordinate monomial.
-/

module
public import P.Arithmetic.W.WittDeterminantVanishingSteps

@[expose] public section

noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

private theorem indexWeight_single_zeroth_coord (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : CoordIndex fun _ : κ => n)
    (hWitness : v.1.2 = 0) : indexWeight p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [indexWeight, Finsupp.weight_single]
  simp only [coordWeight, hWitness, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem const_coeff_pow_in_relation_space_holds : ConstCoeffPowInRelationSpace := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : CoordIndex fun _ : κ => n := ⟨(q, 0), hn⟩
  have hdeg := indexWeight_single_zeroth_coord p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [weightAtLeast, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, hdeg]
    · rw [weightAtMost, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, hdeg]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
