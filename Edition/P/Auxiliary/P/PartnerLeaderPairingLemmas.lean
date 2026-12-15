/- Reading edition
Develops a scatter operation along injective labels and a partner involution with leaders
for opposite-pair data, proving pairing constraints hold exactly when values agree across
partners.
-/

module

public import P.Auxiliary.P.PermutationHittingAndTaggedPairs

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairingNetwork
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

section commutant_bound_of_pow_sub
variable {I G N A B T V : Type} {ac : I → Prop}

lemma pairing_iff_of_involution (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {isAscending : G → N → F} {tg : G → N → T}
    {evalCoeffs : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ isAscending (p i) (k i) ≠ isAscending (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, TaggedPairing (fa g) (isAscending g) (tg g) (evalCoeffs g)) ↔ ∀ i, ac i → evalCoeffs (p i) (k i) =
        evalCoeffs (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, hSigmaSpec⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), hSigmaSpec, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma two_sided_pairing_iff (p : I → G) (indexA : I → A) (indexB : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ indexA i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ indexB i = n)
    (ht : ∀ i, ac i → tb (p i) (indexB i) = ta (p i) (indexA i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (indexA i) = ta (p j) (indexA j) → i = j) :
    (∀ g, TaggedPairing (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (indexA i) = vb (p i) (indexB i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (indexA i) = ta (p j) (indexA j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (pairing_iff_of_involution (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map indexA indexB) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have hTagI := ht i a <;> have hTagRight := ht j b <;>
      simp only [← e] at t hTagRight <;> simp [t, hTagI, hTagRight]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end commutant_bound_of_pow_sub

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def activeFiberValue (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma scatter_apply (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : activeFiberValue ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [activeFiberValue, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma scatter_eq_zero {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : activeFiberValue ac ν v s = 0 := dite_eq_right h
lemma eq_scatter_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = activeFiberValue ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => scatter_apply hν, fun s => scatter_eq_zero⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [scatter_apply hν a, h.1 i a]
    · rw [scatter_eq_zero e, h.2 s e]
lemma scatter_flag_eq_one_iff {R : Type} {v : I → R → F} {r : R} (hWitness : ∀ i, v i r = 1) (s : S) :
    activeFiberValue ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold activeFiberValue
  split_ifs with h <;> simp [h, hWitness]
end mv

section mapInvariant
variable {J CodeBit Kv L : Type} {c : J → Bool ⊕ CodeBit → F} {i j : J}

abbrev GroupAction2 (c : J → Bool ⊕ CodeBit → F) (i : J) : Prop := c i (.inl true) = 1
abbrev pairLabel (c : J → Bool ⊕ CodeBit → F) (i : J) : F := c i (.inl false)
def partner (c : J → Bool ⊕ CodeBit → F) : J → J := (inv2 c).choose
def routedValue (c : J → Bool ⊕ CodeBit → F) (i : J) : J := if pairLabel c i = 0 then i else partner c i
def lead [Zero L] (c : J → Bool ⊕ CodeBit → F) (component2 : J → L) (i : J) : L :=
    if GroupAction2 c i then component2 (routedValue c i) else 0

lemma partner_is_pairing (h : hasOppositePairs c) : isPairingInvolution c (partner c) := (inv2 c).choose_spec h
lemma partner_partner2 (h : hasOppositePairs c) (i : J) : partner c (partner c i) = i := (partner_is_pairing h i).1
lemma same_key_iff (h : hasOppositePairs c) (a : GroupAction2 c i) : sameActiveKey c i j ↔ j = i ∨ j = partner c i :=
    (((partner_is_pairing h) i).2.2 a).2 j
lemma same_key_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : sameActiveKey c i (partner c i) :=
    (same_key_iff h a).2 (.inr rfl)
lemma active_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : GroupAction2 c (partner c i) := (same_key_partner h a).2.1
lemma label_ne_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : pairLabel c i ≠ pairLabel c (partner c i) :=
    (((partner_is_pairing h) i).2.2 a).1
lemma leader_cases (i : J) : routedValue c i = i ∨ routedValue c i = partner c i := by
  unfold routedValue
  split_ifs <;> simp
lemma active_leader (h : hasOppositePairs c) (a : GroupAction2 c i) : GroupAction2 c (routedValue c i) := by
  rcases leader_cases (c := c) i with e | e <;> rw [e]
  exacts [a, active_partner h a]
lemma leader_label_eq_zero (h : hasOppositePairs c) (a : GroupAction2 c i) : pairLabel c (routedValue c i) = 0 := by
  have := label_ne_partner h a
  unfold routedValue
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma leader_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : routedValue c (partner c i) = routedValue c i := by
  have := label_ne_partner h a
  unfold routedValue
  rw [partner_partner2 h]
  by_cases r : pairLabel c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma eq_of_leader_eq (h : hasOppositePairs c) (e : routedValue c i = routedValue c j) : j = i ∨ j = partner c i := by
  rcases leader_cases (c := c) i with a | a <;> rcases leader_cases (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, partner_partner2 h])
  · exact .inr e.symm
  · exact .inl (by rw [← partner_partner2 h j, ← e, partner_partner2 h])

lemma pairing_iff_opposite_pairs {V : Type} (w : J → V) : TaggedPairing (GroupAction2 c) (pairLabel c) (fun j k => c j (.inr k)) w ↔
    hasOppositePairs c ∧ ∀ i, GroupAction2 c i → w i = w (partner c i) := by
  by_cases h : hasOppositePairs c
  · simp only [h, true_and]
    refine taggedPairing_iff_partner_values (partner c) fun i a => ⟨active_partner h a, label_ne_partner h a, fun k b => ?_⟩
    rw [← same_key_iff h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma pair_consistency_indicator_eq (x : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : pairConsistencyIndicator x =
    indicator2 (hasOppositePairs (fun j k => x (j, .inl k)) ∧
    ∀ i, GroupAction2 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (partner (fun j k => x (j, .inl k)) i, .inr k)) :=
  (pairing_indicator_eq x).trans (bool_indicator_congr (pairing_iff_opposite_pairs (c := fun j k => x (j,
      .inl k)) fun j k => x (j, .inr k)))

lemma leader_pairing_iff {G X IsPlaneNorm V : Type} [Zero L] (h : hasOppositePairs c) (p : J → G) (k : J →
    IsPlaneNorm) (component2 : J → L) {fb : G → F × IsPlaneNorm → F}
    {ta : G → X → L} {tb : G → F × IsPlaneNorm → L} {va : G → X → V} {vb : G → F × IsPlaneNorm → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, GroupAction2 c i ∧ p i = g ∧ (pairLabel c i, k i) = n)
    (hp : ∀ i, GroupAction2 c i → p (partner c i) = p i) (ht : ∀ i, GroupAction2 c i → tb (p i) (pairLabel c i,
        k i) = lead c component2 i)
    (hi : ∀ i j, GroupAction2 c i → GroupAction2 c j → p i = p j → pairLabel c i = pairLabel c j → component2 i = component2 j → i = j) :
    (∀ g, TaggedPairing (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, GroupAction2 c i → vb (p i) (pairLabel c i, k i) = vb (p (partner c i)) (pairLabel c (partner c i), k (partner c i)) := by
  have pl : ∀ i, GroupAction2 c i → p (routedValue c i) = p i := fun i a => by
    rcases leader_cases (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (pairing_iff_of_involution (partner c) p (fun i => .inr (pairLabel c i, k i)) ?_ (fun i a =>
      ⟨active_partner h a, hp i a, label_ne_partner h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have hTagRight := ht j b
    rw [← e] at hTagRight
    simp only [Sum.elim_inr, ht i a, hTagRight, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => eq_of_leader_eq h (hi _ _ (active_leader h a) (active_leader h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [leader_label_eq_zero h a, leader_label_eq_zero h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [leader_partner h a]]
end mapInvariant

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
