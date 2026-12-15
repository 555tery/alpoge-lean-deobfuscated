/- Reading edition
Builds closure of computably definable relations on complex sequences under reindexing,
computable predicates, polynomial zero sets, ring endomorphisms, existential projection,
boolean branching, conjunction, disjunction, and list quantifiers, then packages the
relation-closure interface.
-/

import P.Arithmetic.I.InterleavedVariableReindexing

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable

namespace RelationClosureStep

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem definable_comp_reindex {R : β → (ℕ → ℂ) → Prop} {f : α → β} {v : α × ℕ → ℕ} (hR : IsDiophantineRel R)
    (hf : Computable f) (hWitness : Computable v) : IsDiophantineRel fun a x => R (f a) fun i => x (v (a, i)) := by
  obtain ⟨E, hE, hBounds⟩ := hR
  refine ⟨fun a => (E (f a)).map (renameVars2 (reindexEven fun i => v (a, i))),
    computable_map_reindex (ρ := fun p : α × ℕ => reindexEven (fun i => v (p.1, i)) p.2) (computable_reindexEven hWitness)
      (hE.comp hf), fun a x => ?_⟩
  dsimp only
  rw [hBounds]
  refine exists_congr fun y => ?_
  show VanishesOn2 _ _ ↔ VanishesOn2 _ _
  rw [is_saturated_reindex_iff, mixRows_comp_reindexEven]

theorem definable_of_computable_pred {P : α → Prop} (hP : ComputablePred P) : IsDiophantineRel fun a (_ : ℕ → ℂ) => P a := by
  obtain ⟨inst, hP⟩ := hP
  refine ⟨fun a => bif decide (P a) then [] else [constOne], Computable.cond hP (Computable.const _)
    (Computable.const _), fun a x => ?_⟩
  by_cases h : P a
  · simp only [h, decide_true, Bool.cond_true, true_iff]
    exact ⟨0, is_saturated_nil _⟩
  · simp only [h, decide_false, Bool.cond_false, false_iff]
    rintro ⟨y, hy⟩
    have h1 := hy constOne (List.mem_singleton_self _)
    rw [val_constOne] at h1
    exact one_ne_zero h1

theorem bidefinable_mvpoly_zero {p : α → MvPolynomial ℕ ℤ} (hp : IsComputablePolyFamily p) : IsDecidableDiophantine fun a x => aeval x (p a) = 0 := by
  obtain ⟨c, hc, hcSpec⟩ := hp
  have key : ∀ a (x y : ℕ → ℂ), (renameVars2 (fun j => 2 * j) (c a)).val (interleave6 x y) = aeval x (p a) := by
    intro a x y
    rw [val_reindex, ← hcSpec, aeval_val_X]
    congr 1
    funext j
    exact mixRows_even x y j
  have hr : Computable fun a => renameVars2 (fun j => 2 * j) (c a) :=
    computable_reindex (ρ := fun p : α × ℕ => 2 * p.2) (by fun_prop) hc
  refine ⟨⟨fun a => [renameVars2 (fun j => 2 * j) (c a)], Computable2.tailComplementSum.prepend (Computable.const []) hr, fun a x => ?_⟩,
    ⟨fun a => [pre 1 (renameVars2 (fun j => 2 * j) (c a)) ++ [(true, [])]],
      Computable2.tailComplementSum.prepend (Computable.const []) (Computable2.tailComplementSum.list_append2 (computable_pre hr) (Computable.const _)), fun a x => ?_⟩⟩
  · show _ ↔ ∃ y, VanishesOn2 _ _
    simp only [is_saturated_singleton_iff, key, exists_const]
  · show _ ↔ ∃ y, VanishesOn2 _ _
    simp only [is_saturated_singleton_iff, val_append, val_pre, key, val_neg_one, mixRows_one]
    constructor
    · intro h
      exact ⟨fun _ => (aeval x (p a))⁻¹, by simp [h]⟩
    · rintro ⟨y, hy⟩ h
      rw [h, mul_zero, zero_add] at hy
      exact absurd hy (by norm_num)

theorem definable_ringHom_invariant {R : α → (ℕ → ℂ) → Prop} (hR : IsDiophantineRel R) :
    ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x) := by
  obtain ⟨E, -, hBounds⟩ := hR
  intro a x σ h
  obtain ⟨y, hy⟩ := (hBounds a x).1 h
  refine (hBounds a _).2 ⟨σ ∘ y, fun c hc => ?_⟩
  rw [mixRows_comp_ring_hom, ← ringHom_map_val2, hy c hc, map_zero]

theorem definable_exists_seq {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : IsDiophantineRel fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) :
    IsDiophantineRel fun a x => ∃ y, R a x y := by
  obtain ⟨E, hE, hBounds⟩ := hR
  refine ⟨fun a => (E a).map (renameVars2 reassocIndex), computable_map_reindex (ρ := fun p : α × ℕ => reassocIndex p.2) computable_reassocIndex hE,
    fun a x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (hBounds a (interleave6 x y)).1 (by simpa only [mixRows_even, mixRows_odd] using hy)
    refine ⟨interleave6 y w, ?_⟩
    show VanishesOn2 _ _
    rw [is_saturated_reindex_iff, mixRows_reassoc]
    exact hw
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (2 * i), ?_⟩
    have hu' : VanishesOn2 (E a) (interleave6 (interleave6 x fun i => u (2 * i)) fun i => u (2 * i + 1)) := by
      rw [← mixRows_reassoc, mixRows_even_odd]
      exact (is_saturated_reindex_iff _ _ _).1 hu
    simpa only [mixRows_even, mixRows_odd] using (hBounds a _).2 ⟨_, hu'⟩

theorem definable_ball_list {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : IsDiophantineRel R) (hl : Computable l) :
    IsDiophantineRel fun a x => ∀ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, hBounds⟩ := hR
  refine ⟨fun a => (l a).flatMap fun b => (E (a, b)).map (renameVars2 (pairOddIndex (encode b))),
    Computable2.tailComplementSum.list_flat_map hl (h := fun a b => (E (a, b)).map (renameVars2 (pairOddIndex (encode b))))
      (computable_map_reindex (ρ := fun p : (α × β) × ℕ => pairOddIndex (encode p.1.2) p.2)
        (computable_pairOddIndex (k := fun p : α × β => encode p.2) (Computable.encode.comp Computable.snd)) hE),
    fun a x => ?_⟩
  simp only [hBounds]
  show (∀ b ∈ l a, ∃ y, VanishesOn2 (E (a, b)) (interleave6 x y)) ↔ ∃ y, VanishesOn2 _ (interleave6 x y)
  simp only [is_saturated_flatMap_iff, is_saturated_reindex_iff, mixRows_comp_pairOddIndex]
  constructor
  · intro h
    choose! Y hY using h
    refine ⟨fun n => (decode (α := β) n.unpair.1).elim 0 fun b => Y b n.unpair.2, fun b hb => ?_⟩
    simpa [Nat.unpair_pair, encodek] using hY b hb
  · rintro ⟨y, hy⟩ b hb
    exact ⟨_, hy b hb⟩

theorem computable_branch_var : Computable guardIndex :=
  (by fun_prop : Computable fun e : ℕ => 2 * (1 + Nat.pair e 0) + 1)

theorem computable_pre_code {γ : Type} [Primcodable γ] {t : γ → ℕ} {c : γ → SearchProcedure2} (ht : Computable t)
    (hc : Computable c) : Computable fun a => pre (t a) (c a) := by
  unfold pre
  exact Computable2.tailComplementSum.map hc (h := fun a m => (m.1, t a :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (Computable2.tailComplementSum.prepend (Computable.snd.comp Computable.snd) (ht.comp Computable.fst)))

theorem computable_tagged_system {E : α × β → List SearchProcedure2} (hE : Computable E) :
    Computable fun p : α × β => guardedSystem (E p) (encode p.2) := by
  have h1 : Computable fun q : (α × β) × SearchProcedure2 => renameVars2 (fun j => shiftedPairOddIndex (encode q.1.2) j) q.2 :=
    computable_reindex (ρ := fun q : ((α × β) × SearchProcedure2) × ℕ => shiftedPairOddIndex (encode q.1.1.2) q.2)
      (computable_shiftedPairOddIndex (k := fun q : (α × β) × SearchProcedure2 => encode q.1.2)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) Computable.snd
  have h2 : Computable fun q : (α × β) × SearchProcedure2 =>
      pre (guardIndex (encode q.1.2)) (renameVars2 (shiftedPairOddIndex (encode q.1.2)) q.2) :=
    computable_pre_code (computable_branch_var.comp (Computable.encode.comp (Computable.snd.comp Computable.fst))) h1
  unfold guardedSystem
  exact Computable2.tailComplementSum.map hE (h := fun p c => pre (guardIndex (encode p.2)) (renameVars2 (shiftedPairOddIndex (encode p.2)) c)) h2

theorem computable_branch_selector {l : α → List β} (hl : Computable l) :
    Computable fun a => inverseSumPoly ((l a).map encode) := by
  unfold inverseSumPoly
  exact Computable2.tailComplementSum.list_append2 (Computable2.tailComplementSum.map (Computable2.tailComplementSum.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => (false, [1, guardIndex e]))
      ((Computable.const false).pair (Computable2.tailComplementSum.prepend (Computable2.tailComplementSum.prepend (Computable.const [])
        (computable_branch_var.comp Computable.snd)) (Computable.const 1)))) (Computable.const _)

theorem definable_bex_list {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : IsDiophantineRel R) (hl : Computable l) :
    IsDiophantineRel fun a x => ∃ b ∈ l a, R (a, b) x := by
  classical
  obtain ⟨E, hE, hBounds⟩ := hR
  refine ⟨fun a => inverseSumPoly ((l a).map encode) :: (l a).flatMap fun b => guardedSystem (E (a, b)) (encode b),
    Computable2.tailComplementSum.prepend (Computable2.tailComplementSum.list_flat_map hl (h := fun a b => guardedSystem (E (a, b)) (encode b)) (computable_tagged_system hE))
      (computable_branch_selector hl), fun a x => ?_⟩
  simp only [hBounds]
  show (∃ b ∈ l a, ∃ y, VanishesOn2 (E (a, b)) (interleave6 x y)) ↔ ∃ y, VanishesOn2 _ (interleave6 x y)
  simp only [is_saturated_cons_iff, inverseSumPoly_val, is_saturated_flatMap_iff, guardedSystem_saturated_iff, mixRows_one, mixRows_guardIndex, mixRows_comp_shiftedPairOddIndex]
  simp only [List.map_map, Function.comp_def]
  constructor
  · rintro ⟨b, hb, hyPos, hy0⟩
    let Y : ℕ → ℂ := fun i => if i = 0 then (((l a).filter fun b' => decide (b' = b)).length : ℂ)⁻¹ else
      if (i - 1).unpair.1 = encode b then (if (i - 1).unpair.2 = 0 then 1 else hyPos ((i - 1).unpair.2 - 1)) else 0
    have hY : ∀ e j, Y (1 + Nat.pair e j) = if e = encode b then (if j = 0 then 1 else hyPos (j - 1)) else 0 := by
      intro e j
      simp [Y, Nat.unpair_pair]
    have hlen : (((l a).filter fun b' => decide (b' = b)).length : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, by simp⟩)).ne'
    refine ⟨Y, ?_, fun b' hb' c hc => ?_⟩
    · simp only [hY, encode_inj, ↓reduceIte]
      rw [sum_ite_eq_filter_length]
      simp [Y, hlen]
    · by_cases h : b' = b
      · subst h
        have hy : (fun j => Y (1 + Nat.pair (encode b') (j + 1))) = hyPos := by
          funext j
          simp [hY]
        rw [hy, hy0 c hc, mul_zero]
      · simp [hY, h]
  · rintro ⟨y, h1, h2⟩
    have hS : ((l a).map fun b => y (1 + Nat.pair (encode b) 0)).sum ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub] at h1
      exact neg_ne_zero.2 one_ne_zero h1
    obtain ⟨b, hb, hNonzero⟩ : ∃ b ∈ l a, y (1 + Nat.pair (encode b) 0) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, ne_eq, not_not] at hc
      exact hS (List.sum_eq_zero (by simpa using hc))
    exact ⟨b, hb, fun j => y (1 + Nat.pair (encode b) (j + 1)), fun c hc => (mul_eq_zero.1 (h2 b hb c hc)).resolve_left hNonzero⟩

theorem definable_bool_cond {R S : α → (ℕ → ℂ) → Prop} (hR : IsDiophantineRel R) (hS : IsDiophantineRel S) :
    IsDiophantineRel fun (p : α × Bool) x => bif p.2 then R p.1 x else S p.1 x := by
  obtain ⟨E, hE, hBounds⟩ := hR
  obtain ⟨F, hF, hFAux⟩ := hS
  refine ⟨fun p => bif p.2 then E p.1 else F p.1,
    Computable.cond Computable.snd (hE.comp Computable.fst) (hF.comp Computable.fst), fun p x => ?_⟩
  obtain ⟨a, _ | _⟩ := p <;> simp [hBounds, hFAux]

theorem definable_and3 {R S : α → (ℕ → ℂ) → Prop} (hR : IsDiophantineRel R) (hS : IsDiophantineRel S) :
    IsDiophantineRel fun a x => R a x ∧ S a x :=
  diophantine_congr (definable_ball_list (l := fun _ => [true, false]) (definable_bool_cond hR hS) (Computable.const _)) fun a x => by simp [and_comm]

theorem definable_or2 {R S : α → (ℕ → ℂ) → Prop} (hR : IsDiophantineRel R) (hS : IsDiophantineRel S) :
    IsDiophantineRel fun a x => R a x ∨ S a x :=
  diophantine_congr (definable_bex_list (l := fun _ => [true, false]) (definable_bool_cond hR hS) (Computable.const _)) fun a x => by simp [or_comm]

end RelationClosureStep

theorem definable_relation_closure_package : RelationClosureStep := fun _ _ =>
  { comp := fun hR hf hWitness => RelationClosureStep.definable_comp_reindex hR hf hWitness
    pure := fun hP => RelationClosureStep.definable_of_computable_pred hP
    zero := fun hp => RelationClosureStep.bidefinable_mvpoly_zero hp
    and := fun hR hS => RelationClosureStep.definable_and3 hR hS
    or := fun hR hS => RelationClosureStep.definable_or2 hR hS
    all := fun hR hl => RelationClosureStep.definable_ball_list hR hl
    any := fun hR hl => RelationClosureStep.definable_bex_list hR hl
    ex := fun hR => RelationClosureStep.definable_exists_seq hR
    map := fun hR => RelationClosureStep.definable_ringHom_invariant hR }

end ArithmeticCore.SearchHeights2
