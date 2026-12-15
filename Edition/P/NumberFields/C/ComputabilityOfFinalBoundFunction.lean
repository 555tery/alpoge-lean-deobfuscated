/- Reading edition
Proves that the final bound function built from a computable base bound is computable, by
expressing finite range sums through Nat.rec and iterating a computable transformation
seven times.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements

namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open ArithmeticCore.V.Vojta (jump2)

namespace ImportedVojtaBoundComputability

private theorem sum_range_eq_nat_rec (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_range11 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_eq_nat_rec]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem computable_imported_base_bound3 {B : ℕ → ℕ} (hB : Computable B) : Computable (importedBaseBound B) := by
  have hAdd2 : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have hPowBound8 : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (hAdd2 2) (hAdd2 2)
  exact Primrec.nat_add.to_comp.comp hPowBound8 ((computable_sum_range11 hB).comp (hAdd2 1))

private theorem computable_iterate_jump5 (hIndexJ : ArithmeticCore.V.Vojta.GrowthAmplificationComputable) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (jump2^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hIndexJ _ ih

end ImportedVojtaBoundComputability

open ImportedVojtaBoundComputability in
theorem computable_final_bound3 : ImportedVojtaBoundComputability := fun hIndexJ _ hB =>
  computable_iterate_jump5 hIndexJ (computable_imported_base_bound3 hB) 7

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
