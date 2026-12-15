/- Reading edition
Chooses compatible Frobenius reductions at every prime, installs them in the cone input
and transports the associated degree theory.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2
import P.NumberFields.E.EquivariantFrobeniusBaseChange

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory

theorem exists_compatible_reduction (A : ArithmeticModel) (P : Nat.Primes) :
    ∃ r : FrobeniusPointReduction A.toEquivariantModel (A.placeEmbedding P) (algClosureZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (algClosureZMod P)) (S : A.M.Sub ι),
      FiniteRankModel.size2 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = FiniteRankModel.size2 (M :=
          r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := exists_frobenius_base_change (K' := algClosureZMod P) (restrictFrobeniusPointReduction (ZMod P)
      (frobeniusPointReductionAtPrime A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def chosenReduction (A : ArithmeticModel) (P : Nat.Primes) : FrobeniusPointReduction A.toEquivariantModel
    (A.placeEmbedding P) (algClosureZMod P) :=
  (exists_compatible_reduction A P).choose

noncomputable def _root_.AuxiliaryTheory.ArithmeticModel.withChosenReductions (A : ArithmeticModel) : ArithmeticModel :=
  { A with
    res := fun P => (chosenReduction A P).res
    red := fun P => (chosenReduction A P).red
    dim_red := fun P => (chosenReduction A P).dim_red
    redStep := fun P => (chosenReduction A P).redStep
    map_renaming_eq_action := fun P => (chosenReduction A P).map_renaming_eq_action
    red_add := fun P => (chosenReduction A P).red_add
    red_shift_bounds := fun P => (chosenReduction A P).red_shift_bounds }

theorem chosen_reductions_compatible (A : ArithmeticModel) : FrobeniusInvariantImageDimension A.withChosenReductions :=
  fun P _ _ _ _ t S => (exists_compatible_reduction A P).choose_spec t S

def _root_.AuxiliaryTheory.DegreeTheory.withChosenReductions {A : ArithmeticModel} (d : DegreeTheory A) :
    DegreeTheory A.withChosenReductions :=
  { d with }

theorem exists_compatible_cone_input : FrobeniusInvariantConeExistence := fun ⟨A⟩ => ⟨A.withChosenReductions,
    chosen_reductions_compatible A⟩

end ArithmeticCore.NumberFields
