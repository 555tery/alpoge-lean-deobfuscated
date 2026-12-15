/- Reading edition
Builds the definable logic closure structure, supplying constant, negation, conjunction,
disjunction, and quantifier rules from a growth bound and code size estimates.
-/

import P.Vojta.D.DefinableDependentConnectives
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial DefinableDependentConnectives

theorem definable_logic_holds : DefinableLogicStatement := by
  rintro LiftConsistency SL ⟨G, hG, L⟩
  exact {
    pure := definable_pure L
    not := definable_not hG L
    and := definable_and4 hG L
    or := definable_or3 hG L
    imp := definable_imp2 hG L
    iff := definable_iff hG L
    forallIndex := fun hIndexJ h => definable_forall_finite hG L hIndexJ (h _ (Hom.sigmaProj _ _) fun p => p.2)
    existsIndex := fun hIndexJ h => definable_exists_finite hG L hIndexJ (h _ (Hom.sigmaProj _ _) fun p => p.2)
    forallBoundedNat := fun hn h => definable_forall_le2 hG L hn (h _ (Hom.sigmaProj _ fun π => Fin (_ + 1)) (fun p =>
        p.2.val) (shiftChain_fin_val hn))
    existsBoundedNat := fun hn h => definable_exists_le hG L hn (h _ (Hom.sigmaProj _ fun π => Fin (_ + 1)) (fun p =>
        p.2.val) (shiftChain_fin_val hn))
    existsFiber := definable_exists_ext_type hG L
    forallFiber := definable_ext_of_iff
    forallFunction := fun h => definable_exists_vec hG L (h _ (Hom.adjoinProj _ _) (fun _ x => x.2) (definableFamily_ext_coords L _))
    existsFunction := fun h => definable_forall_vec hG L (h _ (Hom.adjoinProj _ _) (fun _ x => x.2) (definableFamily_ext_coords L _))
    forallScalar := fun h => definable_exists_scalar hG L (h _ (Hom.adjoinProj _ fun _ => Unit) (fun _ x =>
        x.2 ()) (definableValue_ext_var L))
    existsScalar := fun h => definable_forall_scalar hG L (h _ (Hom.adjoinProj _ fun _ => Unit) (fun _ x =>
        x.2 ()) (definableValue_ext_var L))
    given := definable_dependent_exists_of_pullback hG L
    implication := definable_and_of_pullback hG L
    var := definableFamily_ext_coords L
    zero := tower_submodules_aeval_eq_zero hG L
    subst := definable_subst hG L SL
    invariance_under_change_of_realization := relation_transfer_of_comparable LiftConsistency }

end ArithmeticCore.Vojta
