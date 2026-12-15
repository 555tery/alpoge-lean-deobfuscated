/- Reading edition
Proves evaluation and computability laws for reindexing signed polynomial codes and
multiplying by variables, and characterizes simultaneous vanishing of lists of codes.
-/

import P.Arithmetic.C.ComputableDefinabilityFramework
import P.AdditionalResults.C.ComputableFunctionClosureRules

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2

namespace RelationClosureStep

def renameVars2 (ρ : ℕ → ℕ) (c : SearchProcedure2) : SearchProcedure2 := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : SearchProcedure2) : SearchProcedure2 := c.map fun m => (m.1, t :: m.2)

def constOne : SearchProcedure2 := [(false, [])]

def VanishesOn2 (E : List SearchProcedure2) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem val_reindex {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : SearchProcedure2) (z : ℕ → R) :
    (renameVars2 ρ c).val z = c.val (z ∘ ρ) := by
  simp [renameVars2, SearchProcedure2.val, Function.comp_def]

theorem val_pre {R : Type} [CommRing R] (t : ℕ) (c : SearchProcedure2) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, SearchProcedure2.val]
  | cons m c ih =>
    simp only [pre, SearchProcedure2.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem val_append {R : Type} [CommRing R] (p q : SearchProcedure2) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [SearchProcedure2.val]

theorem val_constOne {R : Type} [CommRing R] (z : ℕ → R) : constOne.val z = 1 := by
  simp [constOne, SearchProcedure2.val]

theorem val_neg_one {R : Type} [CommRing R] (z : ℕ → R) : SearchProcedure2.val z [(true, [])] = -1 := by
  simp [SearchProcedure2.val]

theorem ringHom_map_val2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : SearchProcedure2) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [SearchProcedure2.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem aeval_val_X (c : SearchProcedure2) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := ringHom_map_val2 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem mixRows_even (x y : ℕ → ℂ) (k : ℕ) : interleave6 x y (2 * k) = x k := by
  unfold interleave6; split_ifs with h
  · congr 1; omega
  · omega

theorem mixRows_odd (x y : ℕ → ℂ) (k : ℕ) : interleave6 x y (2 * k + 1) = y k := by
  unfold interleave6; split_ifs with h
  · omega
  · congr 1; omega

theorem mixRows_even_odd (u : ℕ → ℂ) : interleave6 (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold interleave6; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem mixRows_comp_ring_hom (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : interleave6 (σ ∘ x) (σ ∘ y) = σ ∘ interleave6 x y := by
  funext j; unfold interleave6; simp only [Function.comp]; split_ifs <;> rfl

theorem is_saturated_nil (z : ℕ → ℂ) : VanishesOn2 [] z := by simp [VanishesOn2]

theorem is_saturated_singleton_iff (c : SearchProcedure2) (z : ℕ → ℂ) : VanishesOn2 [c] z ↔ c.val z = 0 := by simp [VanishesOn2]

theorem is_saturated_cons_iff (c : SearchProcedure2) (E : List SearchProcedure2) (z : ℕ → ℂ) : VanishesOn2 (c :: E) z ↔ c.val z = 0 ∧ VanishesOn2 E z := by
  simp [VanishesOn2]

theorem is_saturated_reindex_iff (ρ : ℕ → ℕ) (E : List SearchProcedure2) (z : ℕ → ℂ) : VanishesOn2 (E.map (renameVars2 ρ)) z ↔ VanishesOn2 E (z ∘ ρ) := by
  simp only [VanishesOn2, List.forall_mem_map, val_reindex]

theorem is_saturated_flatMap_iff {β : Type} (l : List β) (g : β → List SearchProcedure2) (z : ℕ → ℂ) :
    VanishesOn2 (l.flatMap g) z ↔ ∀ b ∈ l, VanishesOn2 (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computable_reindex {ρ : α × ℕ → ℕ} {c : α → SearchProcedure2} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => renameVars2 (fun j => ρ (a, j)) (c a) :=
  Computable2.tailComplementSum.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (Computable2.tailComplementSum.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computable_map_reindex {ρ : α × ℕ → ℕ} {E : α → List SearchProcedure2} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (renameVars2 fun j => ρ (a, j)) :=
  Computable2.tailComplementSum.map hE (h := fun a c => renameVars2 (fun j => ρ (a, j)) c)
    (computable_reindex (ρ := fun p : (α × SearchProcedure2) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computable_pre {t : ℕ} {c : α → SearchProcedure2} (hc : Computable c) : Computable fun a => pre t (c a) :=
  Computable2.tailComplementSum.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (Computable2.tailComplementSum.prepend (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end RelationClosureStep

end ArithmeticCore.SearchHeights2
