/- Reading edition
Encodes up to 256 signed monomial tables in one function and constructs auxiliary tests
for function graphs, weight predicates and packed active values.
-/

module

public import P.Auxiliary.F.FourVertexEqualityRepresentation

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

namespace FourVertex

lemma mono_eq_sign_mul_mono_one (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : LaurentPoly) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma mono_zero_exponent (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : LaurentPoly) := by
  rw [mono_eq_sign_mul_mono_one, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_zero_sign (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_if_eq_indicator_mul (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = indicator2 p * mono i a := by
  by_cases h : p <;> simp [h, mono_zero_sign]

def HasUnitMonomialCost (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, DependsOnOneCoord (g · k)) → hasSizeBound 1 fun x => mono i (ψ (g x))

structure SignedMonomialTable where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] SignedMonomialTable.fin

lemma exists_combined_monomial_table {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → SignedMonomialTable) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.Has2 i φ → ∀ m, HasUnitMonomialCost V i (T m).ψ := by
  obtain ⟨embed⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (embed m) = m := ⟨_, Function.leftInverse_invFun embed.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine congr_fun2 (hasSizeBound.of_has_mono hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (embed m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact DependsOnOneCoord.dite2 (fun _ => hg _) fun _ => DependsOnOneCoord.const _
    · exact DependsOnOneCoord.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (embed m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def evalGraphClosure {InputVar E : Type} (f : (InputVar → F) → E → F) (y : InputVar ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma graph_table_exponent_zero {InputVar E : Type} (f : (InputVar → F) → E → F) (y : InputVar ⊕ E →
    F) : (evalGraphClosure f y).2 = 0 := by
  unfold evalGraphClosure; split_ifs <;> rfl
lemma mono_graph_table_eq_indicator {InputVar E : Type} (i : ℕ) (f : (InputVar → F) → E → F) (c : InputVar → F) (a : E → F) :
    mono i (evalGraphClosure f (Sum.elim c a)) = indicator2 (a = f c) :=
  (mono_if_eq_indicator_mul ..).trans (by rw [mono_zero_exponent]; exact mul_one _)

variable [V : Val] {ι InputVar E StepIndex J : Type} {s i : ℕ}

lemma auxiliary_substitute_graph_table [Nonempty ι] [Fintype StepIndex] [Fintype E] {f : (InputVar → F) → E →
    F} (hf : HasUnitMonomialCost V i (evalGraphClosure f))
    {cd : (ι → F) → StepIndex → InputVar → F} (hc : ∀ b k, DependsOnOneCoord (cd · b k)) {Φ : (ι ⊕ StepIndex × E →
        F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (card (StepIndex × E) + (card StepIndex + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := prod_uniform fun b : StepIndex => hf (ι ⊕ StepIndex × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).reindex2 Sum.inl, DependsOnOneCoord.coord3 _])
  refine congr_fun2 (of_size_le (sum_aux_vars (h1.mul h)) (by simp)) fun x => ?_
  simp only [mono_graph_table_eq_indicator, Sum.elim_inl, Sum.elim_inr, prod_boolIndicator]
  rw [← sum_indicator_eq_mul_right (fun p : StepIndex × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma auxiliary_weight_predicate [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (a · j)) (Q : ℕ → Prop) :
    hasSizeBound (4000 * (card J + 1)) fun x => indicator2 (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine of_size_le (elim_unique_witness (indicator_and (weight_count_circuit (w := l + 1) (fun j =>
      (ha j).reindex2 Sum.inl) fun k => DependsOnOneCoord.coord3 (.inr k))
    (circuit_comp_coords (fun k => DependsOnOneCoord.coord3 (.inr k)) fun o => indicator2 (Q (binaryEncode o)))) (fun x =>
        binaryDecode (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨eq_binaryDecode_of_encode_eq h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : binaryEncode (binaryDecode (l + 1) (wt (a x))) = wt (a x) := binaryEncode_binaryDecode ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma auxiliary_pack_active_values [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, DependsOnOneCoord (act · j)) (hWitness : ∀ j, DependsOnOneCoord (val · j))
    (ho : ∀ j, DependsOnOneCoord (out · j)) : hasSizeBound (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      indicator2 (∀ o, out x o = valueAtRank (act x · = 1) (val x) (ε o)) := by
  refine congr_fun2 (of_size_le (compaction_rule ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => hWitness j) fun j _ => ho _) ?_) fun x => bool_indicator_congr ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, compact_apply_comm, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma packed_value_zero_of_weight_le [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : valueAtRank (a · = 1) v n = 0 :=
  @compact_of_card_le Val.empty2 _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma packed_eq_iff_active_eq [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, valueAtRank (a · = 1) v (ε o) = valueAtRank (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@compact_congr Val.empty2 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨growthRate (a · = 1) j, (@rank_lt_card Val.empty2 _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @compact_at_rank Val.empty2 _ _ _ _ (a · = 1) _ _ hj] using this

end FourVertex
end
end AuxiliaryTheory.SignedSumProduct
