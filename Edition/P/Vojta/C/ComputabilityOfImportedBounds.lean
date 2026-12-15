/- Reading edition
Shows that finite range sums, the base bound and all iterated jumps of computable
functions are computable, hence the imported bound is computable given an amplification
hypothesis.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection

@[expose] public section

namespace ArithmeticCore.V.Vojta

private theorem computable_sum_range7 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem computable_baseBound {B importedBlockSize : ℕ → ℕ} (hB : Computable B) (hs : Computable importedBlockSize) :
    Computable (importedBaseBound B importedBlockSize) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (importedBlockSize j) + 1) * (importedBlockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computable_sum_range7 term).comp (add 1))

private theorem computable_iterate_jump (hIndexJ : GrowthAmplificationComputable) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (jump2^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hIndexJ _ (computable_iterate_jump hIndexJ hG n)

theorem imported_bound_computable : EffectiveHeightComputability := by
  intro hIndexJ B importedBlockSize hB hs imported_bound_spec
  have he : Computable (importedVojtaBound B importedBlockSize) :=
    computable_iterate_jump hIndexJ (computable_baseBound hB hs) 7
  exact ⟨he, importedVojtaBound B importedBlockSize, growthValue (importedVojtaBound B importedBlockSize), he,
      he.comp Primrec.nat_add.to_comp,
    imported_bound_spec.2.1⟩

end ArithmeticCore.V.Vojta
