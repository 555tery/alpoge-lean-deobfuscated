/- Reading edition
Proves computability of the effective base bound using the supplied threshold
computability result and closure of computable functions under finite sums.
-/

import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.C.ComputableIterationAndPowerTowers
import P.Arithmetic.C.ComputableDegreeAndHeightBounds

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open ArithmeticCore.V.Vojta

private theorem computable_sum_range10 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_imported_base_bound2 : Computable (importedBaseBound E.importedConstantZero importedBlockSize) := by
  have hB : Computable E.importedConstantZero := E.AdmissibleBounds.vanishing_threshold_computability.2 _ _
      E.UniformDimensionBounds.computable_of_id_and_square E.AdmissibleBounds.vanishing_threshold_computability.1
  have hs : Computable importedBlockSize := E.AdmissibleBounds.computable_transfer_bound
      E.AdmissibleBounds.primrec_two_nat_pow E.AdmissibleBounds.computable_nat_arithmetic
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.importedConstantZero (importedBlockSize j) + 1) * (importedBlockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computable_sum_range10 term).comp (add 1))

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
