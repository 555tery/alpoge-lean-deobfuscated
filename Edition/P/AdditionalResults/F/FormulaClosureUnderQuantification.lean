/- Reading edition
Derives implication and universal quantification over finite indices and complex vectors
from the underlying language operations and primitive recursive encodings.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms

set_option autoImplicit false
namespace Complexes.FormulaClosure
open Complexes.FirstOrder3 Complexes.FirstOrder3.NatCoded Function

theorem language_imp (L : DefinabilityLogic) {P Q : ℕ → (ℕ → ℂ) → Prop} (p : L.G P) (q : L.G Q) : L.G fun k t => P k t → Q k t := by
  simpa only [not_and, not_not] using L.not _ (L.and _ _ p (L.not _ q))
theorem definable_coord_eq_zero (L : DefinabilityLogic) {v : ℕ → ℕ} (h : Primrec v) : L.G fun k t => t (v k) = 0 := by
  simpa only [comp_apply, left_eq_add] using L.reindex2 _ id (fun k _ => v k) L.add Primrec.id (h.comp Primrec.fst)
theorem language_unpaired_primrec_rel (L : DefinabilityLogic) {m : ℕ → ℕ → Prop} (h : PrimrecRel m) : L.G fun k _ => m k.unpair.1 k.unpair.2 :=
  L.nat _ (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
theorem primrec_two_mul_add_one {v : ℕ → ℕ} (h : Primrec v) : Primrec fun k => 2 * v k + 1 := Primrec.nat_double_succ.comp h
theorem interleave_odd (t u : ℕ → ℂ) (n : ℕ) : interleave t u (2 * n + 1) = u n := by
  rw [interleave, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

variable {Γ : EncodedContext} {ι : Γ.α → Type} [∀ a, NatCoded (ι a)]
theorem isFormula_imp3 {P Q : Γ.α → Prop} (p : IsFormula Γ P) (q : IsFormula Γ Q) : IsFormula Γ fun a => P a → Q a :=
  p.elim fun _ p => q.elim fun _ q => ⟨_, language_imp _ p.1 q.1, fun a => imp_congr (p.2 a) (q.2 a)⟩
theorem isFormula_forall_index4 (T : IsPrimrecBoundedIndex Γ ι) {P : ∀ a, ι a → Prop} (h : IsFormula (Γ.finiteIndex ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.pow_bound_le_counting_bound _ b (language_imp _ (language_unpaired_primrec_rel _ pm) g) pb, fun a => ⟨fun h n _ u => ?_, fun h i => (e ⟨a, i⟩).2 (h _ ((t a).1 i) ?_)⟩⟩
  · rw [Nat.unpair_pair] at u
    obtain ⟨i, rfl⟩ := ((t a).2 n).1 u
    exact (e ⟨a, i⟩).1 (h i)
  · rw [Nat.unpair_pair]
    exact ((t a).2 _).2 ⟨i, rfl⟩
theorem isFormula_forall_vector3 (T : IsPrimrecBoundedIndex Γ ι) {P : ∀ a, (ι a → ℂ) → Prop} (h : IsFormula (Γ.flattenMatrix ι) fun z => P z.1 z.2) : IsFormula Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (language_imp _ (Γ.L.pow_bound_le_counting_bound _ b (language_imp _ (Γ.L.not _ (language_unpaired_primrec_rel _ pm)) (definable_coord_eq_zero _ (primrec_two_mul_add_one (Primrec.snd.comp Primrec.unpair)))) pb) g) pb, fun a => ?_⟩
  simp only [Nat.unpair_pair, interleave_odd, (t a).2]
  refine ⟨fun h u u1 huBound => ?_, fun h x => (e ⟨a, x⟩).2 (h _ (fun n l => extend_apply' _ _ _ fun ⟨i, w⟩ => (w ▸ (t a).1 i).not_ge l) fun n _ w => extend_apply' _ _ _ w)⟩
  have : u = extend cd (fun i : ι a => u (cd i)) 0 := funext fun n => by
    by_cases w : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := w
      rw [inj.extend_apply]
    · rw [extend_apply' _ _ _ w]
      exact (lt_or_ge n _).elim (huBound n · w) (u1 n)
  rw [this]
  exact (e ⟨a, _⟩).1 (h _)
theorem isFormula_coord_eq (T : IsPrimrecBoundedIndex Γ ι) {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : IsFormula ((Γ.flattenMatrix ι).finiteIndex fun z => ι z.1) fun z => z.1.2 z.2 = x z.1.1 z.2 := by
  obtain ⟨b, m, pb, -, t⟩ := T
  obtain ⟨Q, g, e⟩ := h
  refine ⟨_, Γ.L.reindex2 Q id (fun k n => if n % 2 = 0 then n else if n = 1 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1) g Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) ((primrec_two_mul_add_one (Primrec.snd.comp Primrec.unpair)).comp Primrec.fst)
        ((primrec_two_mul_add_one (pb.comp (Primrec.fst.comp Primrec.unpair))).comp Primrec.fst))), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (congrArg (Q _) (funext fun n => ?_)).to_iff⟩
  simp only [comp_apply, Nat.unpair_pair]
  split_ifs with p q
  · simp only [interleave, p, ite_true]
  · rw [q, interleave_odd, inj.extend_apply]
    exact (interleave_odd _ _ 0).trans (inj.extend_apply _ _ ())
  · rw [interleave_odd, extend_apply' _ _ _ fun ⟨j, w⟩ => ((t a).1 j).ne w, interleave, ite_eq_right p]
    exact extend_apply' _ _ _ fun ⟨_, (w : 0 = n / 2)⟩ => by omega

theorem formula_closure_rules : FormulaClosure2 := ⟨fun Γ _ _ ⟨_, g, e⟩ => ⟨⟨_, Γ.L.not _ g, fun a => (e a).not⟩, fun ⟨_, g', e'⟩ => ⟨_, Γ.L.and _ _ g g', fun a => (e a).and (e' a)⟩⟩,
  fun Γ _ ⟨q, h, e⟩ => ⟨_, Γ.L.nat q h, e⟩, fun Γ ι _ _ T => ⟨fun _ => isFormula_forall_index4 T, fun P h => ⟨isFormula_forall_vector3 T h, fun x v => by
    have T' : IsPrimrecBoundedIndex (Γ.flattenMatrix ι) fun z => ι z.1 := T.imp fun _ => Exists.imp fun _ u => ⟨u.1, u.2.1, fun z => u.2.2 z.1⟩
    simpa only [← funext_iff, forall_eq] using isFormula_forall_vector3 T (P := fun a y => (∀ i, y i = x a i) → P a y)
      (isFormula_imp3 (isFormula_forall_index4 T' (P := fun z i => z.2 i = x z.1 i) (isFormula_coord_eq T v)) h)⟩⟩⟩
end Complexes.FormulaClosure
