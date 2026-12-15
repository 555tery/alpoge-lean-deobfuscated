/- Reading edition
Defines four-vertex schemes with masked agreement and flag weight constraints, proves
invariance under state encoding, and bounds the representation size of their generated
sums.
-/

module

public import P.Auxiliary.S.SignedMonomialTablesAndPacking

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

def shareChannel (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => sharedEdgeIndex v b = sharedEdgeIndex v' b
def maskedAgreement {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', shareChannel ch v v' → d v e = d v' e

structure Scheme2 (St E squareCoords Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → squareCoords → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace Scheme2
variable {St CodeState E squareCoords Y StepIndex InputVar ι : Type} [Fintype E] [Fintype StepIndex]
    [Fintype squareCoords] (S : Scheme2 St E squareCoords Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : LaurentPoly :=
  ∑ d : Fin 4 → E → F, indicator2 (maskedAgreement (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def flagWeightsSatisfy (Q : squareCoords → ℕ → Prop) (st : StepIndex → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def evaluate [Fintype St] (i : ℕ) (Q : squareCoords → ℕ → Prop) (x : StepIndex → Fin 4 → Y → F) : LaurentPoly :=
  ∑ st : StepIndex → St, indicator2 (S.flagWeightsSatisfy Q st) * ∏ b, S.term i (st b) (x b)
def combinedMask (st : StepIndex → St) (ch : Option Bool) (p : StepIndex × E) : F := S.mask (st p.1) ch p.2
def vertexProduct (i : ℕ) (v : Fin 4) (st : StepIndex → St) (x : StepIndex → Y → F) (d : StepIndex × E → F) : LaurentPoly :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma wt_combined_mask (st : StepIndex → St) (ch) : wt (S.combinedMask st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma prod_terms_eq_sum_vertex_products (i : ℕ) (st : StepIndex → St) (x : StepIndex → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → StepIndex × E → F, indicator2 (maskedAgreement (S.combinedMask st) d) * ∏ v, S.vertexProduct i v st (x · v) (d v) := by
  simp only [term, ← sum_prod_pi]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_boolIndicator, prod_comm]
  refine congrArg₂ _ (bool_indicator_congr ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def centeredMatrixOfCode (enc : St → CodeState) (dec : CodeState → St) : Scheme2 CodeState E squareCoords Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma generated_eq_of_state_encoding [Fintype St] [Fintype CodeState] {enc : St → CodeState} {dec : CodeState →
    St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : StepIndex → Fin 4 → Y → F) : (S.centeredMatrixOfCode enc dec).evaluate i Q x = S.evaluate i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, centeredMatrixOfCode, hb, mono_zero_sign]
  · simp only [flagWeightsSatisfy, term, centeredMatrixOfCode, h, if_true]

def packedVertexRule (S : Scheme2 (InputVar → F) E squareCoords Y) (v : Fin 4) (y : InputVar ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure LocallyRealizable (S : Scheme2 (InputVar → F) E squareCoords Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, HasUnitMonomialCost V i (evalGraphClosure fun c => S.mask c ch)
  flag : HasUnitMonomialCost V i (evalGraphClosure S.flag)
  τ : ∀ v, HasUnitMonomialCost V i (S.packedVertexRule v)

lemma exists_universal_scheme_rule [Fintype InputVar] [Fintype Y] (S : Scheme2 (InputVar →
    F) E squareCoords Y) {a R : ℕ} (h1 : card InputVar + card squareCoords ≤ a)
    (h2 : card InputVar + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.Has2 i φ → S.LocallyRealizable V i := by
  obtain ⟨φ, hTableSpec, hTableAux⟩ := exists_combined_monomial_table (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, evalGraphClosure fun c => S.mask c ch⟩) (Sum.elim (fun _ =>
        ⟨_, evalGraphClosure S.flag⟩) fun v => ⟨_, S.packedVertexRule v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (InputVar ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (InputVar ⊕ squareCoords) ≤ a)
      · exact (by simpa using h2 : card (InputVar ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (graph_table_exponent_zero _ y)).trans_le (by simp)
      · exact (congrArg abs (graph_table_exponent_zero _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, hTableSpec, fun V i h => ⟨fun ch => hTableAux V i h (.inl ch), hTableAux V i h (.inr (.inl ())),
    fun v => hTableAux V i h (.inr (.inr v))⟩⟩

section Encoding
variable [V : Val] {S : Scheme2 (InputVar → F) E squareCoords Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → StepIndex → InputVar → F}

lemma flag_indicator_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) (Q : squareCoords → ℕ → Prop) :
    hasSizeBound (5000 * (card squareCoords + 1) * (card StepIndex + 1)) fun x => indicator2 (S.flagWeightsSatisfy Q (cd x)) := by
  refine of_size_le (auxiliary_substitute_graph_table hS.flag hc (indicator_forall fun k : squareCoords =>
      auxiliary_weight_predicate (a := fun x b => x (.inr (b, k)))
    (fun b => DependsOnOneCoord.coord3 _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card StepIndex * card squareCoords)]

lemma vertex_product_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) (v :
    Fin 4) {y : (ι → F) → StepIndex → Y → F}
    (hy : ∀ b k, DependsOnOneCoord (y · b k)) {d : (ι → F) → StepIndex × E → F} (hd : ∀ p, DependsOnOneCoord (d · p)) :
    hasSizeBound (card StepIndex) fun x => S.vertexProduct i v (cd x) (y x) (d x) :=
  of_size_le (prod_uniform fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma masked_agreement_size_bound (hS : S.LocallyRealizable V i) (hc : ∀ b k, DependsOnOneCoord (cd · b k)) {d : (ι →
    F) → Fin 4 → StepIndex × E → F}
    (hd : ∀ v p, DependsOnOneCoord (d · v p)) : hasSizeBound (3 * card StepIndex + 51 * card (StepIndex × E)) fun x =>
        indicator2 (maskedAgreement (S.combinedMask (cd x)) (d x)) := by
  have := indicator_forall fun ch : Option Bool => auxiliary_substitute_graph_table (hS.mask ch) hc
      (indicator_forall fun p : StepIndex × E =>
    indicator_forall fun v : Fin 4 => indicator_forall fun v' : Fin 4 => atom_relation (DependsOnOneCoord.coord3 (.inr p))
        ((hd v p).reindex2 Sum.inl)
      ((hd v' p).reindex2 Sum.inl) fun m a b => m = 1 → shareChannel ch v v' → a = b)
  refine congr_fun2 (of_size_le this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => bool_indicator_congr ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma generated_size_bound [Fintype InputVar] (hS : S.LocallyRealizable V i) (Q : squareCoords → ℕ → Prop) {y : (ι →
    F) → StepIndex → Fin 4 → Y → F}
    (hy : ∀ b v k, DependsOnOneCoord (y · b v k)) : hasSizeBound (card (StepIndex × InputVar) + 5000 *
        (card squareCoords + 2) * (card StepIndex + 1) + 55 * card (StepIndex × E))
      fun x => S.evaluate i Q (y x) := by
  let A := (ι ⊕ StepIndex × InputVar) ⊕ Fin 4 × StepIndex × E
  have h1 : hasSizeBound _ fun x : A → F => indicator2 (maskedAgreement (S.combinedMask fun b k =>
      x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.vertexProduct i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (masked_agreement_size_bound hS (fun _ _ => DependsOnOneCoord.coord3 _) fun _ _ =>
        DependsOnOneCoord.coord3 _).mul (prod_uniform fun v => vertex_product_size_bound hS (fun _ _ =>
        DependsOnOneCoord.coord3 _) v
      (fun b k => (hy b v k).reindex2 fun j => (.inl (.inl j) : A)) fun _ => DependsOnOneCoord.coord3 _)
  have h2 := sum_aux_vars ((flag_indicator_size_bound (ι := ι ⊕ StepIndex × InputVar) (cd := fun x b k =>
      x (.inr (b, k))) hS (fun _ _ => DependsOnOneCoord.coord3 _) Q).mul
    (sum_aux_vars h1))
  refine congr_fun2 (of_size_le h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [evaluate, prod_terms_eq_sum_vertex_products, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_uncurry]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_uncurry (A := Fin 4)]
end Encoding
end Scheme2
end FourVertex
end
end AuxiliaryTheory.SignedSumProduct
