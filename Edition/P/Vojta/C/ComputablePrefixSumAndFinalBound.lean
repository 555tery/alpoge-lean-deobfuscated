/- Reading edition
Expresses finite prefix sums via natural recursion to prove their computability, deduces
computability of iterated growth jumps, and establishes computability of the
sevenfold-jumped bound.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta

namespace EffectiveHeightComputability

private theorem sum_range_eq_nat_rec2 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_range8 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_range_eq_nat_rec2]
  have hStep17 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) hStep17

private theorem computable_imported_base_bound {B importedBlockSize : ℕ → ℕ} (hB : Computable B) (hs : Computable importedBlockSize) :
    Computable (importedBaseBound B importedBlockSize) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (importedBlockSize j) + 1) * (importedBlockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computable_sum_range8 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computable_iterate_jump3 (hj : GrowthAmplificationComputable) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (jump2^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end EffectiveHeightComputability

open EffectiveHeightComputability in
theorem imported_bound_computable : EffectiveHeightComputability := by
  intro hj B importedBlockSize hB hs imported_bound_spec
  have hWitness : Computable (importedVojtaBound B importedBlockSize) := computable_iterate_jump3 hj
      (computable_imported_base_bound hB hs) 7
  exact ⟨hWitness, importedVojtaBound B importedBlockSize, growthValue (importedVojtaBound B importedBlockSize), hWitness,
    hWitness.comp₂ Primrec.nat_add.to_comp, imported_bound_spec.2.1⟩

end ArithmeticCore.V.Vojta
