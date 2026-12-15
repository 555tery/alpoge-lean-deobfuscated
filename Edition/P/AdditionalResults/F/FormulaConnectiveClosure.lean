/- Reading edition
Proves that definable formulas are preserved under logical equivalence, negation,
conjunction, universal quantification over finite indices and complex vectors, and
substitution, assembling the formula closure package.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
import P.AdditionalResults.P.PrimitiveRecursiveCodingHelpers

set_option autoImplicit false
namespace Complexes.NumericalLemmas
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded

theorem interleave_two_mul_add_one (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [interleave, a, b, ite_false]
variable {Γ : EncodedContext} {P Q : Γ.α → Prop}
theorem isFormula_congr3 (h : IsFormula Γ P) (e : ∀ a, Q a ↔ P a) : IsFormula Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem isFormula_not3 (h : IsFormula Γ P) : IsFormula Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem isFormula_and3 (h : IsFormula Γ P) (h' : IsFormula Γ Q) : IsFormula Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] (T : IsPrimrecBoundedIndex Γ ι)
include T
theorem isFormula_forall_index5 (P : ∀ a, ι a → Prop) (h : IsFormula (Γ.finiteIndex ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.pow_bound_le_counting_bound _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp primrec_unpair_fst primrec_unpair_snd)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem isFormula_forall_vector4 (P : ∀ a, (ι a → ℂ) → Prop) (h : IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.pow_bound_le_counting_bound _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp primrec_unpair_fst primrec_unpair_snd)))
    (Γ.L.not _ (Γ.L.reindex2 _ id _ Γ.L.add Primrec.id primrec_odd_unpair_snd)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, interleave_two_mul_add_one, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← extend_comp_eq_of_zero_off_range (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : Vec2 Γ x) : IsFormula Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : IsFormula ((Γ.flattenMatrix ι).finiteIndex fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.reindex2 _ id _ g Primrec.id (primrec_codeSelector hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show interleave (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = interleave (Γ.arr a) (Function.extend cd y 0) (reindexInterleavedCoordinates b ((Γ.enc a).pair (cd i)) j)
    rw [reindexInterleavedCoordinates, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [interleave, h1, ite_true]
    · rw [interleave_two_mul_add_one, inj.extend_apply]
      simp only [interleave, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [interleave_two_mul_add_one, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [interleave, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := isFormula_forall_index5 (Γ := Γ.flattenMatrix ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact isFormula_congr3 (isFormula_forall_vector4 T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (isFormula_not3 (isFormula_and3 s (isFormula_not3 h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem formula_closure_rules : Complexes.FirstOrder3.FormulaClosure2 := ⟨fun _ _ _ h => ⟨isFormula_not3 h, isFormula_and3 h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨isFormula_forall_index5 T, fun P h => ⟨isFormula_forall_vector4 T P h, subst T P h⟩⟩⟩
end Complexes.NumericalLemmas
