/- Reading edition
Uses the identity between opposite entries of a zero-sum integer pair and their gcd
condition to establish the two-term input.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.R.RationalHeightAndOrthogonalityExamples

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem primitive_pair_input : PrimitivePairAndDiscriminantFacts := by
  refine ⟨fun a h0 hg i => ?_, log_abs_discr_rat⟩
  have h1 : a 1 = -a 0 := by omega
  have hNatAbsEq : ∀ j : Fin 2, (a j).natAbs = (a 0).natAbs :=
    Fin.forall_fin_two.2 ⟨rfl, by rw [h1, Int.natAbs_neg]⟩
  have hd : a i ∣ Finset.univ.gcd a :=
    Finset.dvd_gcd fun j _ => Int.natAbs_dvd_natAbs.1 (by rw [hNatAbsEq i, hNatAbsEq j])
  rw [hg] at hd
  exact Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one hd)

end ArithmeticCore.Roth2.Subspace2
