/- Reading edition
Proves that odd-number encodings, Cantor unpairing projections and a parity-based code
selector are primitive recursive, and characterizes extension by zero along an injective
coding.
-/

import Mathlib

set_option autoImplicit false
namespace Complexes.NumericalLemmas

def reindexInterleavedCoordinates (b : ℕ → ℕ) (k j : ℕ) : ℕ := if j % 2 = 0 then j else if j / 2 = 0 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1
theorem primrec_odd {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) : Primrec fun a => 2 * g a + 1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h)
theorem primrec_unpair_fst : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrec_unpair_snd : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrec_codeSelector {b : ℕ → ℕ} (hb : Primrec b) : Primrec₂ (reindexInterleavedCoordinates b) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) (primrec_odd (primrec_unpair_snd.comp Primrec.fst))
      (primrec_odd (hb.comp (primrec_unpair_fst.comp Primrec.fst))))
theorem primrec_odd_unpair_snd : Primrec₂ fun k _ : ℕ => 2 * k.unpair.2 + 1 := primrec_odd (primrec_unpair_snd.comp Primrec.fst)
theorem extend_comp_eq_of_zero_off_range {T : Type} {c : T → ℕ} (h : Function.Injective c) (u : ℕ → ℂ) (z : ∀ n, (¬ ∃ i, c i = n) → u n = 0) : Function.extend c (u ∘ c) 0 = u := by
  funext n
  by_cases e : ∃ i, c i = n
  · obtain ⟨i, rfl⟩ := e
    exact h.extend_apply _ _ i
  · rw [Function.extend_apply' _ _ _ e, z n e]
    rfl
end Complexes.NumericalLemmas
