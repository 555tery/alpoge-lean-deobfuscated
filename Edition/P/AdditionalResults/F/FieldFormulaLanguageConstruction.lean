/- Reading edition
Establishes closure under bounded universal quantification and constructs a formula
language from the computable witness bound principle.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.P.PrimitiveRecursiveSequenceReindexing
set_option autoImplicit false

namespace Complexes.FieldFormulaLanguage

theorem pow_bound_le_counting_bound (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : Good id P) (hb : Primrec b) : Good id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.reindex2 _ _ (prob hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [CodedFieldFormula.holdsOnAssignment, Nat.unpair_pair, h, id]

theorem language_of_computable_witness_bound : Complexes.FirstOrder3.SearchImpliesLogic := fun s => ⟨{
  G := Good id
  add := ⟨.reindex2 _ _ .id primrec_succ_mod_three .add, fun _ _ => eq_comm⟩
  mul := ⟨.reindex2 _ _ .id primrec_succ_mod_three .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (pow_bound_le_counting_bound (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (primrec_indicator_and_iff h).1).imp fun _ o k t => ((primrec_indicator_and_iff h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  reindex2 := fun _ g v ⟨φ, h⟩ hg hvSpec => ⟨.reindex2 g v hg hvSpec φ, fun k t => h (g k) (t ∘ v k)⟩
  pow_bound_le_counting_bound := pow_bound_le_counting_bound
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.reindex2 _ _ .id (Primrec₂.const 1) .add) (.not (.reindex2 _ _ .id (primrec_bounded_odd_shift hb) φ)))), fun k t =>
    (forall_finite_support_iff_not_exists (m := FirstOrder3.interleave) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end Complexes.FieldFormulaLanguage
