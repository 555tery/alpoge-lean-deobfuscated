/- Reading edition
Builds bounded auxiliary representations for Boolean tests, weight thresholds and binary
codes, and reduces growth conditions to weight bounds on finitely many fibers.
-/

module

public import P.Auxiliary.R.RankMatchedTensorSelection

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

namespace IntervalModel
open DecodeBudget
variable [Val] {ι J J' R CodeBit P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma auxiliary_forall {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, hasSizeBound (s j) fun x => indicator2 (p j x)) :
    hasSizeBound (∑ j, s j) fun x => indicator2 (∀ j, p j x) := congr_fun2 (hasSizeBound.prod_sum_size h) fun _ =>
        (prod_boolIndicator _).symm

lemma shifted_auxiliary_prod {s : J → ℕ} {Θ : J → (BinaryVector T → ι → F) → LaurentPoly} (h : ∀ j,
    hasTranslationInvariantSize (s j) (Θ j)) :
    hasTranslationInvariantSize (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, hasTranslationInvariantSize (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (local_rules.loc (representable_one (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact translated_mono_congr (local_rules.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma auxiliary_exists_one_iff [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j,
    DependsOnOneCoord (a · j)) (ho : DependsOnOneCoord o) :
    hasSizeBound (5 * card J + 1) fun x => indicator2 (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine congr_fun2 (SignedSumProduct.Carry2.binary_lt_with_carry (card J) (a := fun _ => 0) (fun _ =>
      DependsOnOneCoord.const _) (fun i => ha (e i)) (DependsOnOneCoord.const 0) ho)
    fun x => bool_indicator_congr (iff_congr Iff.rfl ?_)
  have z : binaryEncode (0 : Fin (card J) → F) = 0 := by simp [binaryEncode_eq_sum]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, binaryEncode_injective.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases zmod2_eq_zero_or_one (a x (e i)) with h | h <;> simp [h]

lemma auxiliary_weight_threshold_iff [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j,
    DependsOnOneCoord (a · j)) (ho : DependsOnOneCoord o)
    (hIndexJ : card J < 2 ^ w) : hasSizeBound (1006 * (card J + w + 1)) fun x => indicator2 (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine of_size_le (elim_unique_witness (B := Fin w) (indicator_and (weight_count_circuit (fun j =>
      (ha j).reindex2 Sum.inl) fun i => DependsOnOneCoord.coord3 (.inr i))
    (SignedSumProduct.Carry2.binary_lt_with_carry w (fun i => DependsOnOneCoord.const (binaryDecode w (min σ
        (card J)) i)) (fun i => DependsOnOneCoord.coord3 (.inr i)) (DependsOnOneCoord.const 0)
      (ho.reindex2 Sum.inl))) (fun x => binaryDecode w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    binaryEncode_binaryDecode ((min_le_right σ _).trans_lt hIndexJ)]
  have e : binaryEncode u = wt (a x) ↔ u = binaryDecode w (wt (a x)) := ⟨eq_binaryDecode_of_encode_eq, fun h =>
      h ▸ binaryEncode_binaryDecode ((le x).trans_lt hIndexJ)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : binaryEncode u = wt (a x) := h
  have := le x
  change min σ (card J) < binaryEncode u ↔ σ < wt (a x)
  omega

def offsetFiberIndex (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev StepFiber (component2 : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // component2 r = some j}

variable {component2 : R → Option (ℕ × Bool)}
lemma fiber_count_eq_weight (κ : R → F) (j) : left_independent_input_proof component2 κ j = wt fun r : StepFiber component2 j => κ r := by
  rw [left_independent_input_proof, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma sum_offset_fiber_card_le : ∑ j : Fin k × Bool, card (StepFiber component2 (offsetFiberIndex i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma fiber_zero_or_offset_index (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, left_independent_input_proof component2 κ j = 0) ∨ ∃ i : Fin k × Bool, offsetFiberIndex i₀ i = j := by
  by_cases h : ∃ r, component2 r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [offsetFiberIndex]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma not_growth_iff_exists_heavy_fiber (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ Good σ component2 κ ↔ ∃ i : Fin k × Bool, σ < left_independent_input_proof component2 κ (offsetFiberIndex i₀ i) := by
  simp only [Good, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := fiber_zero_or_offset_index hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma fiber_sum_bound_iff_offset (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q,
        left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := fiber_zero_or_offset_index hl j
  exacts [by simp [e], h i]

lemma count_growth_failures_le {σ₁ N : ℕ} (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) : dist_sq_le_of_segment (fun q =>
        ¬ Good σ₁ component2 (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * dist_sq_le_of_segment (fun q => ¬ Good σ₁ component2 (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i) := by
        rw [dist_sq_le_of_segment, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (not_growth_iff_exists_heavy_fiber hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => left_independent_input_proof component2 (κ q) (offsetFiberIndex i₀ i))
                (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma auxiliary_growth_failure_iff [Nonempty ι] (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, DependsOnOneCoord (κ · r)) (ho : DependsOnOneCoord o) :
    hasSizeBound (3000 * (card R + (k + 1) * (w + 1))) fun x => indicator2 (o x = 1 ↔ ¬ Good σ component2 (κ x)) := by
  refine of_size_le (elim_unique_witness (B := Fin k × Bool) (indicator_and (auxiliary_forall fun i =>
      auxiliary_weight_threshold_iff (σ := σ)
    (fun r : StepFiber component2 (offsetFiberIndex i₀ i) => (hκ r).reindex2 Sum.inl) (DependsOnOneCoord.coord3 (.inr i))
        ((Fintype.card_subtype_le _).trans_lt hR))
    (auxiliary_exists_one_iff (fun i => DependsOnOneCoord.coord3 (.inr i)) (ho.reindex2 Sum.inl))) (fun x i =>
        indicator2 (σ < left_independent_input_proof component2 (κ x) (offsetFiberIndex i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← fiber_count_eq_weight, funext_iff, eq_indicator_iff_one_iff,
      not_growth_iff_exists_heavy_fiber hl]
    exact and_congr_right fun h => by simp only [h]
  · have := sum_offset_fiber_card_le (component2 := component2) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma shifted_auxiliary_fiber_sum_bound {Q : Type} [Fintype Q] (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, DependsOnOneCoord (κ · q r)) :
    hasTranslationInvariantSize (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      indicator2 (∀ j, ∑ q : BinaryVector T × Q, left_independent_input_proof component2 (κ (x q.1) q.2) j ≤ σ) := by
  refine translated_mono_congr (shifted_auxiliary_prod fun i : Fin k × Bool => weight_sum_le_local (J :=
      Q × StepFiber component2 (offsetFiberIndex i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (sum_offset_fiber_card_le (component2 := component2) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_boolIndicator, fiber_sum_bound_iff_offset hl]
    simp only [fiber_count_eq_weight, wt, card_filter, Fintype.sum_prod_type]

def centeredMatrixOfCode (e : CodeBit ≃ Fin w) (n : ℕ) (t : CodeBit) : F := binaryDecode w n (e t)
lemma eq_binary_code_iff_encode_eq (e : CodeBit ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : CodeBit → F) :
    t = centeredMatrixOfCode e n ↔ binaryEncode (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, centeredMatrixOfCode] using binaryEncode_binaryDecode h, fun q => funext fun i => ?_⟩
  simpa [centeredMatrixOfCode] using congrFun (eq_binaryDecode_of_encode_eq q) (e i)
lemma code_injective_of_lt (e : CodeBit ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, centeredMatrixOfCode e a =
    centeredMatrixOfCode e b → a = b :=
  fun a ha b hb q => ((eq_binary_code_iff_encode_eq e (ha.trans_le h) _).1 rfl).symm.trans
      ((eq_binary_code_iff_encode_eq e (hb.trans_le h) _).1 q)

lemma auxiliary_binary_code_relation [Nonempty ι] [Fintype CodeBit] (e : CodeBit ≃ Fin w) (hIndexJ : card J <
    2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ CodeBit → F} {c' : (ι → F) → J' → Bool ⊕ CodeBit → F} (hc : ∀ j t, DependsOnOneCoord (c · j t))
    (hc' : ∀ j t, DependsOnOneCoord (c' · j t)) :
    hasSizeBound (10 * (card J + card J' + 1) * (w + 1)) fun x => indicator2 (IsIntervalEncoding (centeredMatrixOfCode e)
        (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, height_bound_of_offdiag S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt hIndexJ
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  refine (circuit_substitute_encoded (G := Fin (card J + 1)) (v := fun x g => height_bound_of_offdiag (c x · (.inl true) =
      1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        binaryEncode (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = centeredMatrixOfCode e (slotNumber j)) ∧
        (c' x j (.inl true) = 1 ↔ slotNumber j < n (.last _)))
    (prefix_count_circuit (fun j => (hc j _).reindex2 Sum.inl) fun t i => v (t, i))
    (congr_fun2 (indicator_and
      (indicator_forall fun j => indicator_and (atom_relation ((hc j (.inl false)).reindex2 Sum.inl) (.const 0)
          (.const 0) fun a _ _ => a = 0)
        (circuit_indicator_eq (fun i => (hc j (.inr (e.symm i))).reindex2 Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (indicator_forall fun j => indicator_and
        (indicator_and (atom_relation ((hc' j (.inl false)).reindex2 Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (circuit_indicator_eq (fun t => (hc' j (.inr t)).reindex2 Sum.inl) fun t => .const (centeredMatrixOfCode e (slotNumber j) t)))
        (SignedSumProduct.Carry2.binary_lt_with_carry w (fun i => .const (binaryDecode w (slotNumber j) i)) (fun i =>
            v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).reindex2 Sum.inl)))) fun x => ?_)).mono ?_ fun x => bool_indicator_congr ?_
  · simp only [binaryEncode_injective.eq_iff, zero_ne_one, and_false, or_false, binaryEncode_binaryDecode
      ((slotNumber_lt_card _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, height_bound_of_offdiag S (Fintype.equivFin J j).castSucc = growthRate S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, height_bound_of_offdiag S (Fin.last (card J)) = dist_sq_le_of_segment S := prefixCount_card
    have hCodeLtPow : ∀ (S : J → Prop) j, growthRate S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => eq_binary_code_iff_encode_eq e (hCodeLtPow S j) fun t => c x j (.inr t)]
    simp only [IsIntervalEncoding, funext_iff, sourceRankCode, targetRankCode, Sum.forall, Bool.forall_bool,
        Sum.elim_inl, Sum.elim_inr, cond, indicator_eq_one_self,
      and_true, eq_indicator_iff_one_iff]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {expression : (P ⊕ W₀ → F) → LaurentPoly} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma auxiliary_eval_with_fixed_inputs [Nonempty ι] (h : hasPlainSizeBound s expression) (ha : DependsOnOneCoord a)
    (hp : ∀ i, DependsOnOneCoord (p · i)) (hy : ∀ i, DependsOnOneCoord (y · i)) :
    hasSizeBound (10 * card W₀ + 10 * s) fun x => unselectedFactor expression (a x) (p x) (y x) :=
  circuit_ite ha (circuit_indicator_eq hy fun _ => .const 0) ((hasSizeBound.lift h).comp (g := fun x =>
      Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma auxiliary_eval_with_parameters [Nonempty ι] (h : hasPlainSizeBound s expression) (ha : DependsOnOneCoord a)
    (hp : ∀ i, DependsOnOneCoord (p · i)) (hy : ∀ i, DependsOnOneCoord (y · i)) :
    hasSizeBound (10 * s + 10 * (card P + card W₀)) fun x => selectedFactor expression (a x) (p x) (y x) :=
  circuit_ite ha ((hasSizeBound.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (indicator_and (circuit_indicator_eq hp fun _ => .const 0) (circuit_indicator_eq hy fun _ => .const 0))

end IntervalModel
end
end AuxiliaryTheory.SignedSumProduct
