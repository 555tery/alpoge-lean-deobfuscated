/- Reading edition
Uses bounded table lookups to simulate relations under a change of valuation, transfers
representations of indexed families, and verifies decoding of bounded signed exponent
pairs.
-/

module

public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {ι : Type} {s b T : ℕ}

def lookupCost (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma exists_partition_card_fiber_le (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma representable_parallel_lookup [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (hIndexJ : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, DependsOnOneCoord (a · j k)) (ho : ∀ j k, DependsOnOneCoord (o · j k)) :
    hasSizeBound (lookupCost s b) fun x => indicator2 (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := exists_partition_card_fiber_le J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, hasSizeBound (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      indicator2 (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine of_size_le (circuit_lookup_eq (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => DependsOnOneCoord.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (indicator_forall one).mono ?_ fun x => bool_indicator_congr ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, lookupCost]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.IsCompatibleEncoding (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  hVar : ∀ t, W.Has2 (V.var t) dec
  hDecEnc : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def relationLookupKey (nm : V.Index7 → N → F) (f : @LocalRelation V) (v : @RelationInput V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def valuationLookupTable [Nonempty V.Index7] (nm : V.Index7 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def evalWithLookup (dec : (K → F) → SignType × ℤ) (f : @LocalRelation V) (v : @RelationInput V → F) (o : K → F) : LaurentPoly :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma evalWithLookup_eq [Nonempty V.Index7] (h : W.IsCompatibleEncoding V dec enc) {nm : V.Index7 → N → F} (hn : nm.Injective)
    (f : @LocalRelation V) (v : @RelationInput V → F) : evalWithLookup dec f v (valuationLookupTable nm enc
        (relationLookupKey nm f v)) = @LocalRelation.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [evalWithLookup, valuationLookupTable, relationLookupKey, LocalRelation.ev, Sum.elim_inr, Sum.elim_inl, h.hDecEnc]
    rw [Function.leftInverse_invFun hn c.1]

lemma lookup_key_depends_on_one_coord [Nonempty ι] (nm : V.Index7 → N → F) (f : @LocalRelation V) (arg : @RelationInput V → ι) (k) :
    DependsOnOneCoord fun x : ι → F => relationLookupKey nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact DependsOnOneCoord.const _
  · rcases k with k | k
    exacts [DependsOnOneCoord.const _, (DependsOnOneCoord.coord3 _).map (c.2.2 k)]

lemma representable_evalWithLookup (h : W.IsCompatibleEncoding V dec enc) (f : @LocalRelation V) (arg : @RelationInput V →
    ι) (o : K → ι) :
    @hasSizeBound W ι 10 fun x => evalWithLookup dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (hasSizeBound.val (DependsOnOneCoord.coord3 (arg (.inl 0))) (DependsOnOneCoord.coord3 (arg (.inl 1)))
      (DependsOnOneCoord.coord3 (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [evalWithLookup, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact conditional_rule _ 1 _ _ ((DependsOnOneCoord.coord3 (arg (.inl 0))).map c.2.1) (hasSizeBound.of_has_mono
      (h.hVar c.1) fun k => DependsOnOneCoord.coord3 (o k))

lemma representable_relation_product [Fintype K] [Fintype N] [Nonempty V.Index7] (h : W.IsCompatibleEncoding V dec enc)
    {nm : V.Index7 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @RelationInput V → ι) (rel : C → @LocalRelation V) :
    @hasSizeBound W ι (s * (b + 12) + lookupCost s b) fun x => ∏ c, @LocalRelation.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact congr_fun2 representable_one fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have hApply := @representable_parallel_lookup (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => relationLookupKey nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (valuationLookupTable nm enc)
    (fun c => lookup_key_depends_on_one_coord (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => DependsOnOneCoord.coord3 _
  have read := prod_uniform fun c => representable_evalWithLookup (ι := ι ⊕ C × K) h (rel c) (fun t =>
      .inl (arg c t)) fun k => .inr (c, k)
  refine (sum_aux_vars (hApply.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + lookupCost s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => valuationLookupTable nm enc (relationLookupKey nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have hExtIff : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        valuationLookupTable nm enc (relationLookupKey nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [hExtIff]
    rw [sum_indicator_eq_mul_right code fun u => ∏ c, evalWithLookup dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => evalWithLookup_eq h hn _ _

lemma translated_change_valuation [Fintype K] [Fintype N] [Nonempty V.Index7] (h : W.IsCompatibleEncoding V dec enc)
    {nm : V.Index7 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (BinaryVector T → ι → F) → LaurentPoly}
    (H : @hasTranslationInvariantSize V _ _ s Θ) : @hasTranslationInvariantSize W _ _ (s * (b + 13) + lookupCost s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine translated_mono_congr (translated_sum_aux (translated_product_of_local (representable_relation_product
      h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma exists_injective_variable_code [Nonempty V.Index7] (h : card V.Index7 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.Index7 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.Index7 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.Index7 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.Index7) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem hasFamilySizeWithAdvice.change_valuation [Fintype K] (h : W.IsCompatibleEncoding V dec enc) (h1 : card V.Index7 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (BinaryVector T → ι → F) → LaurentPoly} (H :
        @hasFamilySizeWithAdvice V _ _ _ s α Φ) :
    @hasFamilySizeWithAdvice W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + lookupCost s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [lookupCost]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.Index7 with hE | _
  · refine translated_mono_congr (hasTranslationInvariantSize.lift' (V := V) (V' := W) (fun t =>
      hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (lookupCost s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := exists_injective_variable_code h1
    exact translated_mono_congr (translated_change_valuation h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def encodeSignedExponent (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (binaryDecode b (p.2 + D).toNat))

lemma decode_encodeSignedExponent {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if encodeSignedExponent b D p 0 = 0 then 0 else if encodeSignedExponent b D p 1 = 0 then 1 else -1 : SignType),
      (binaryEncode (fun k : Fin b => encodeSignedExponent b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : encodeSignedExponent b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [encodeSignedExponent]
  · simp only [encodeSignedExponent, Fin.cons_succ]
    rw [binaryEncode_binaryDecode (by simp only at hh; omega)]
    simp only at hh; omega

end
end AuxiliaryTheory.SignedSumProduct
