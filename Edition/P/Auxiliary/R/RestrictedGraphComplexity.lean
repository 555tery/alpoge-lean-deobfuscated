/- Reading edition
Defines graph representations valid on a restricted domain and bounds the cost of
extending outputs, projecting coordinates, performing keyed lookups, and testing weight
thresholds.
-/

module

public import P.Auxiliary.G.GraphSizeBoundsAndRankedSelection
public import P.Auxiliary.B.BoundedLocalProductExpansions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2

def HasGraphOn {ι κ : Type} (TaggedIndex : (ι → F) → Prop) (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  ∃ Φ : (ι ⊕ κ → F) → LaurentPoly, hasPlainSizeBound s Φ ∧ ∀ x, TaggedIndex x → ∀ b, Φ (Sum.elim x b) = indicator2 (b = g x)

variable {ι κ μ : Type} {TaggedIndex : (ι → F) → Prop} {s s' : ℕ} {a : (ι → F) → κ → F} {g : (ι → F) → μ → F}

lemma hasGraphSizeBound.on (h : hasGraphSizeBound s a) : HasGraphOn TaggedIndex s a := ⟨_, h, fun _ _ _ => rfl⟩

lemma HasGraphOn.le {a' : (ι → F) → κ → F} (h : HasGraphOn TaggedIndex s a) (hs : s ≤ s') (e : ∀ x, TaggedIndex x → a' x = a x) :
    HasGraphOn TaggedIndex s' a' := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, of_size_le h1 hs, fun x hx b => by rw [h2 x hx, e x hx]⟩

lemma HasGraphOn.ext (h : HasGraphOn TaggedIndex s a) {Ψ : (κ ⊕ μ → F) → LaurentPoly} (h' : hasPlainSizeBound s' Ψ)
    (e : ∀ x, TaggedIndex x → ∀ b, Ψ (Sum.elim (a x) b) = indicator2 (b = g x)) :
    HasGraphOn TaggedIndex (s + s') fun x => Sum.elim (a x) (g x) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, (reindex_vars h1 (Sum.map id .inl)).mul (reindex_vars h' .inr), fun x hx b => ?_⟩
  have e1 : (fun i => Sum.elim x b (Sum.map id Sum.inl i)) = Sum.elim x fun k => b (.inl k) := by
    funext i; cases i <;> rfl
  have e2 : (fun i => Sum.elim x b (Sum.inr i)) = Sum.elim (fun k => b (.inl k)) fun k => b (.inr k) := by
    funext i; cases i <;> rfl
  rw [e1, e2, h2 x hx]
  by_cases q : (fun k => b (.inl k)) = a x
  · rw [q, e x hx, bool_indicator_of_true rfl, one_mul]
    exact bool_indicator_congr (by simp [funext_iff, ← q])
  · rw [bool_indicator_of_false q, zero_mul, bool_indicator_of_false fun o => q (by rw [o]; rfl)]

lemma HasGraphOn.extend_by_composition (h : HasGraphOn TaggedIndex s a) {f : (κ → F) → μ →
    F} (h' : hasGraphSizeBound s' f) (e : ∀ x, TaggedIndex x → g x = f (a x)) :
    HasGraphOn TaggedIndex (s + s') fun x => Sum.elim (a x) (g x) :=
  h.ext h' fun x hx b => by rw [e x hx]; rfl

lemma HasGraphOn.proj [Fintype κ] [Fintype μ] (h : HasGraphOn TaggedIndex s a) (r : μ → κ) :
    HasGraphOn TaggedIndex (card κ + (s + card μ)) fun x k => a x (r k) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, sum_aux_vars ((reindex_vars h1 (Sum.map .inl id)).mul (circuit_indicator_eq (f := fun x k => x (.inl (.inr k)))
    (g := fun x k => x (.inr (r k))) (fun _ => .coord3 _) fun _ => .coord3 _)), fun x hx b => ?_⟩
  have e1 : ∀ u : κ → F, (fun i => Sum.elim (Sum.elim x b) u (Sum.map Sum.inl id i)) = Sum.elim x u := fun u => by
    funext i; cases i <;> rfl
  simp only [e1, h2 x hx, sum_indicator_eq_mul_right, Sum.elim_inl, Sum.elim_inr]

lemma HasGraphOn.extend_by_keyed_lookup {Q D K V Z : Type} [Fintype Q] [Fintype D] [Fintype K] [Fintype V]
    {N q σ : ℕ} (h : HasGraphOn TaggedIndex s a)
    (queryKey2 : (κ → F) → Q → K → F) (dataKey : (κ → F) → D → K → F) (dataValue : (κ → F) → D → V → F)
    (lq : ∀ j k, DependsOnOneCoord (queryKey2 · j k)) (ld : ∀ j k, DependsOnOneCoord (dataKey · j k)) (lv : ∀ j k,
        DependsOnOneCoord (dataValue · j k))
    {key : Z → K → F} (hCoeffEq20 : key.Injective) (val : (ι → F) → Z → V → F) (queryIndex : (ι → F) → Q → Z)
    (dataIndex : (ι → F) → D → Z) (e1 : ∀ x, TaggedIndex x → ∀ j, queryKey2 (a x) j = key (queryIndex x j))
    (e2 : ∀ x, TaggedIndex x → ∀ j, dataKey (a x) j = key (dataIndex x j) ∧ dataValue (a x) j = val x (dataIndex x j))
    (hExpEqPow2 : ∀ x, TaggedIndex x → ∀ j, ∃ d, dataIndex x d = queryIndex x j) (h1 : card Q + card D ≤ N) (h2 : N ≤ 2 ^ σ)
    (h3 : card K + card V + 1 ≤ q) (h4 : σ + 1 ≤ q) (h5 : 1000 ≤ q) :
    HasGraphOn TaggedIndex (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Q × V => val x (queryIndex x p.1) p.2 := by
  refine h.ext (of_size_le (consistency_rule (κ ⊕ Q × V) (Q ⊕ D) K V σ
    (fun y => Sum.elim (queryKey2 fun i => y (.inl i)) (dataKey fun i => y (.inl i)))
    (fun y => Sum.elim (fun j k => y (.inr (j, k))) (dataValue fun i => y (.inl i))) (by simpa using h1.trans h2)
    (by rintro (j | j) k; exacts [(lq j k).reindex2 _, (ld j k).reindex2 _])
    (by rintro (j | j) k; exacts [.coord3 _, (lv j k).reindex2 _])) ?_) fun x hx b => bool_indicator_congr ?_
  · calc _ ≤ q * N * q * q ^ 2 := by rw [Fintype.card_sum]; gcongr
      _ = _ := by ring
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall, e1 x hx, (e2 x hx _).1, (e2 x hx _).2, hCoeffEq20.eq_iff]
  constructor
  · intro H
    funext ⟨j, k⟩
    obtain ⟨d, hd⟩ := hExpEqPow2 x hx j
    simpa [hd] using congrFun ((H.1 j).2 d hd.symm) k
  · rintro rfl
    exact ⟨fun j => ⟨fun j' o => by simp [o], fun d o => by simp [o]⟩,
      fun d => ⟨fun j o => by simp [o], fun d' o => by simp [o]⟩⟩

lemma HasGraphOn.binomialRowFactor [Fintype μ] (h : HasGraphOn TaggedIndex s g) (hG : hasGraphSizeBound s' fun x (_ :
    Unit) => indicator2 (TaggedIndex x)) :
    hasGraphSizeBound (1 + (s' + (10 * s + 10 * card μ))) fun x k => indicator2 (TaggedIndex x) * g x k := by
  obtain ⟨Φ, h1, h2⟩ := h
  have z : hasPlainSizeBound (card μ) fun y : (ι ⊕ μ) ⊕ Unit → F => indicator2 ((fun k => y (.inl (.inr k))) = 0) :=
    circuit_indicator_eq (fun _ => .coord3 _) fun _ => .const _
  refine congr_fun2 (of_size_le (hasGraphSizeBound.use (hG.reindex2 (R := ι ⊕ μ) .inl)
    (circuit_ite (.coord3 (.inr ())) (reindex_vars h1 .inl) z)) (by simp)) fun y => ?_
  have e : (fun i => y i) = Sum.elim (fun i => y (.inl i)) fun k => y (.inr k) := by funext i; cases i <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff]
  by_cases q : TaggedIndex fun i => y (.inl i)
  · rw [ite_eq_left q, e, h2 _ q]; simp [q]
  · rw [ite_eq_right q]; simp [q, Pi.zero_def]

lemma hasGraphSizeBound.weight_le_indicator {J : Type} [Fintype J] {w : ℕ} (n : ℕ) {act : (ι → F) → J →
    F} (ha : ∀ j, DependsOnOneCoord (act · j))
    (hIndexJ : card J < 2 ^ w) : hasGraphSizeBound (20 * (card J + 1) * (w + 1)) fun x (_ : Unit) => indicator2 (wt (act x) ≤ n) := by
  have v : ∀ t, DependsOnOneCoord fun x : (ι ⊕ Unit) ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hc : ∀ (p : J → Prop) t, binaryEncode (binaryDecode w (height_bound_of_offdiag p t)) =
      height_bound_of_offdiag p t := fun p t => binaryEncode_binaryDecode ((card_le_univ _).trans_lt hIndexJ)
  have hn : binaryEncode (binaryDecode w (min n (card J))) = min n (card J) :=
      binaryEncode_binaryDecode ((min_le_right ..).trans_lt hIndexJ)
  have hw : ∀ x, wt (act x) ≤ n ↔ height_bound_of_offdiag (act x · = 1) (card J) ≤ min n (card J) := fun x => by
    rw [prefixCount_card, le_min_iff, and_iff_left (card_le_univ _), wt]; congr!
  refine of_size_le (elim_unique_witness (indicator_and (prefix_count_circuit (fun j => (ha j).reindex2 fun i =>
      .inl (.inl i)) fun t k => v (t, k))
    (SignedSumProduct.Carry2.binary_lt_with_carry w (fun k => v (.last _, k)) (fun k =>
        DependsOnOneCoord.const (binaryDecode w (min n (card J)) k))
      (DependsOnOneCoord.const 1) (DependsOnOneCoord.coord3 (.inl (.inr ()))))) (fun x p =>
          binaryDecode w (height_bound_of_offdiag (act (fun i => x (.inl i)) · = 1) p.1) p.2)
    fun x b => ?_) (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, hn, ← le_iff_lt_or_eq, hw, funext_iff (α := Unit),
    Unique.forall_iff, eq_indicator_iff_one_iff]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryEncode_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    by rw [h.2, h.1]; rfl⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc _ t, by rw [h]; exact iff_of_eq (congrArg (· ≤ _) (hc _ _).symm)⟩

lemma hasGraphSizeBound.embedded_growth_indicator [Fintype ι] {R : Type} [Fintype R] (e : R ↪ ι) {component2 : R →
    Option (ℕ × Bool)} {i₀ k w : ℕ} (σ : ℕ)
    (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hw : card ι + 2 * k < 2 ^ w) :
    hasGraphSizeBound (50 * (card ι + 2 * k + 1) * (w + 1)) fun x (_ : Unit) =>
      indicator2 ((∀ p, (¬ ∃ r, e r = p) → x p = 0) ∧ DecodeBudget.Good σ component2 fun r => x (e r)) := by
  have hR := Fintype.card_le_of_embedding e
  let indexFibre := fun j : Fin k × Bool => {r // component2 r = some (i₀ + j.1, j.2)}
  have hF : ∑ j, card (indexFibre j) ≤ card R := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
    rintro ⟨⟨j, b⟩, r, h⟩ ⟨⟨j', b'⟩, r', h'⟩ (rfl : r = r')
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel h1)
    rfl
  have h1 : hasGraphSizeBound (∑ j, 20 * (card (indexFibre j) + 1) * (w + 1)) fun (x : ι → F) (j : Fin k × Bool) =>
      indicator2 (wt (fun r : indexFibre j => x (e r)) ≤ σ) :=
    congr_fun2 (hasSizeBound.prod_sum_size fun j => reindex_vars (hasGraphSizeBound.weight_le_indicator (w :=
        w) σ (act := fun x (r : indexFibre j) => x (e r)) (fun _ => .coord3 _)
      (by have := Fintype.card_subtype_le fun r => component2 r = some (i₀ + j.1, j.2); simp only [indexFibre]; omega))
      (Sum.map id fun _ => j)) fun x => by simp [prod_boolIndicator, funext_iff]
  have h2 := hasGraphSizeBound.weight_le_indicator (ι := ι ⊕ Fin k × Bool) (w := w) 0 (J := ι ⊕ Fin k × Bool)
    (act := fun y => Sum.elim (fun p => if ∃ r, e r = p then 0 else y (.inl p)) fun j => y (.inr j) + 1)
    (by rintro (p | j); exacts [(DependsOnOneCoord.coord3 _).map fun a => if ∃ r, e r = p then 0 else a,
        (DependsOnOneCoord.coord3 _).map (· + 1)])
    (by simp; omega)
  refine congr_fun2 (of_size_le (hasGraphSizeBound.use (h1.reindex2 (R := ι ⊕ Unit) .inl)
    (reindex_vars h2 (Sum.elim (Sum.map .inl id) fun u => .inl (.inr u)))) ?_) fun y => bool_indicator_congr ?_
  · rw [← sum_mul, ← mul_sum, sum_add_distrib]
    have := Nat.mul_le_mul_right (w + 1) (hF.trans hR)
    simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      smul_eq_mul]
    nlinarith [Nat.zero_le (k * w), Nat.zero_le (card ι * w)]
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
  refine iff_of_eq (congrArg _ (funext fun _ => bool_indicator_congr ?_))
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, y (.inl i) = x i := ⟨_, fun _ => rfl⟩
  simp only [hx]
  have c : ∀ j : Fin k × Bool, wt (fun r : indexFibre j => x (e r)) = left_independent_input_proof component2 (fun r =>
      x (e r)) (i₀ + j.1, j.2) := fun j => by
    unfold wt left_independent_input_proof
    refine card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext) fun r h => ?_
    have h := (mem_filter.1 h).2
    exact ⟨⟨r, h.1⟩, by simpa using h.2, rfl⟩
  have hNeOneIffEqZero : ∀ a : F, ¬ a = 1 ↔ a = 0 := by decide
  have hIndicatorAddOneEqZero : ∀ p : Prop, (indicator2 p : F) + 1 = 0 ↔ p := fun p => by by_cases p <;> simp [*]; decide
  simp only [c]
  simp only [wt, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, hNeOneIffEqZero, hIndicatorAddOneEqZero, ite_eq_left_iff]
  refine and_congr Iff.rfl ⟨fun h j => h _, fun h j => ?_⟩
  by_cases q : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · simpa [Nat.add_sub_cancel' q.1] using h (⟨j.1 - i₀, by omega⟩, j.2)
  · rw [left_independent_input_proof, filter_eq_empty_iff.2 fun r _ o => q (hl r j o.1)]; simp

end
end AuxiliaryTheory.SignedSumProduct
