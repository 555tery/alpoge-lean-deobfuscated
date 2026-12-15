/- Reading edition
Factors four-vertex scheme sums into ring terms using packed masked coordinates, proves
uniqueness of the block cutoff, and bounds each ring term's representation size.
-/

module

public import P.Auxiliary.F.FourVertexMaskedSchemes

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

def vertexMap : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def channelSide : Fin 4 → Bool := ![false, false, true, true]
lemma channel_of_representative_side : ∀ s, sharedEdgeIndex (vertexMap s) (channelSide s) = s := by decide
lemma channel_side_eq : ∀ v b, channelSide (sharedEdgeIndex v b) = b := by decide

section FiniteIndices3
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def matchesPackedMasks (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = valueAtRank (m none · = 1) d k) ∧ ∀ b j, u b j = valueAtRank (m (some b) · = 1) d (ε b j)

lemma sum_packed_matches_eq_agreement (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (indicator2 (∀ v, matchesPackedMasks ε m (d v) L fun b =>
        u (sharedEdgeIndex v b)) : LaurentPoly) =
      indicator2 (maskedAgreement m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_unique (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => valueAtRank (m none · = 1) (d 0) k,
    fun s j => valueAtRank (m (some (channelSide s)) · = 1) (d (vertexMap s)) (ε (channelSide s) j)), fun v =>
        ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (packed_eq_iff_active_eq (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (packed_eq_iff_active_eq (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : sharedEdgeIndex v b = sharedEdgeIndex v' b)).trans ((h v').2 b k)
  · exact (packed_eq_iff_active_eq (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [channel_side_eq]
    refine (packed_eq_iff_active_eq (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := channel_of_representative_side (sharedEdgeIndex v b)
    rwa [channel_side_eq] at this
  · have := (ha (vertexMap s)).2 (channelSide s) j
    simpa only [channel_of_representative_side] using this

lemma sum_packed_products_eq_masked_sum (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → LaurentPoly) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, indicator2 (matchesPackedMasks ε m d L fun b => u (sharedEdgeIndex v b)) * T v d =
      ∑ d : Fin 4 → J → F, indicator2 (maskedAgreement m d) * ∏ v, T v (d v) := by
  simp only [← sum_prod_pi, prod_mul_distrib, prod_boolIndicator, ← sum_packed_matches_eq_agreement ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end FiniteIndices3

def stageFactor (x w : ℕ) (b : Bool) : BlockCoordinate x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma stage_factor_false_val {x w : ℕ} (j : BlockCoordinate x w) : (stageFactor x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma stage_factor_true_val {x w : ℕ} (j : BlockCoordinate x w) : (stageFactor x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def InThresholdInterval (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma InThresholdInterval.unique3 {w c c' P : ℕ} (h : InThresholdInterval w c P) (h' : InThresholdInterval w c' P) : c = c' := by
  have k : ∀ {a b}, InThresholdInterval w a P → InThresholdInterval w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma sum_block_cutoff_indicator {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1),
    (indicator2 (InThresholdInterval w c P) : LaurentPoly) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_indicator_unique (p := True) (fun _ _ => trivial) fun _ => ?_).trans boolIndicator_true
  have hc : InThresholdInterval w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.unique3 hc)⟩

namespace Scheme2
variable {E squareCoords Y StepIndex InputVar : Type} [Fintype E] [Fintype StepIndex] [Fintype squareCoords]
    [Fintype InputVar] (S : Scheme2 (InputVar → F) E squareCoords Y)
  {x w N : ℕ} (i : ℕ) (Q : squareCoords → ℕ → Prop) (q : StepIndex × InputVar ⊕ Fin N ↪ Fin w)

def maskedVertexSum (c : ℕ) (v : Fin 4) (cd : StepIndex → InputVar → F) (L : Fin N → F) (y : StepIndex → Y →
    F) (u : Bool → BlockCoordinate (x + 1) w → F) :
    LaurentPoly := indicator2 (S.flagWeightsSatisfy Q cd ∧ InThresholdInterval w c (wt (S.combinedMask cd (some false)))) *
  ∑ d : StepIndex × E → F, indicator2 (matchesPackedMasks (stageFactor (x + 1) w) (S.combinedMask cd) d L u) * S.vertexProduct i v cd y d

def ring (e : StepIndex × Y → BlockCoordinate x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w → F) : LaurentPoly :=
  indicator2 (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.maskedVertexSum i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : StepIndex × Y → BlockCoordinate x w}
lemma ring_cutoff_unique {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.unique3 k')

lemma ring_unused_coordinate_zero (hm : ∀ cd : StepIndex → InputVar → F, wt (S.combinedMask cd (some false)) +
    wt (S.combinedMask cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (packed_value_zero_of_weight_le ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [stage_factor_false_val, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [stage_factor_true_val]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma sum_ring_products_eq_generated (hw : 0 < w)
    (hm : ∀ cd : StepIndex → InputVar → F, wt (S.combinedMask cd (some false)) + wt (S.combinedMask cd (some true)) ≤ x * w)
    (hN : ∀ cd : StepIndex → InputVar → F, S.flagWeightsSatisfy Q cd → wt (S.combinedMask cd none) ≤ N) (X :
        Fin 4 × BlockCoordinate x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sharedEdgeIndex v p.1) p.2)) =
    S.evaluate i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (indicator2 p : LaurentPoly) = indicator2 p := fun p => by rw [prod_boolIndicator]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_indicator_injective_extend 0 q q.injective fun a =>
      ∑ u : Fin 4 → BlockCoordinate (x + 1) w → F, ∏ v,
    S.maskedVertexSum i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (sharedEdgeIndex v b) j, sum_comm, sum_sum_type_fun, evaluate, ← sum_uncurry]
  refine sum_congr rfl fun cd _ => ?_
  simp only [maskedVertexSum, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← indicator_mul]
  by_cases hA : S.flagWeightsSatisfy Q fun b k => cd (b, k)
  swap
  · simp only [bool_indicator_of_false hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [sum_block_cutoff_indicator hw (by omega), mul_one, prod_terms_eq_sum_vertex_products, sum_packed_products_eq_masked_sum _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma ring_size_bound [V : Val] (hS : S.LocallyRealizable V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card StepIndex + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (StepIndex × E) + (x + 1) * w ≤ Z) (h4 : card (StepIndex × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    hasSizeBound (10 ^ 6 * (card squareCoords + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ BlockCoordinate x w ⊕ Bool × BlockCoordinate (x + 1) w
  let cd : (ι → F) → StepIndex → InputVar → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, DependsOnOneCoord (cd · b k) := fun _ _ => DependsOnOneCoord.coord3 _
  have hDependsOne : ∀ b k, DependsOnOneCoord fun y : ι ⊕ StepIndex × E → F => cd (fun j => y (.inl j)) b k :=
      fun b k => (lc b k).reindex2 Sum.inl
  have p1 := indicator_forall fun k : Fin w => atom_relation (ι := ι) (DependsOnOneCoord.coord3 (.inl k))
      (DependsOnOneCoord.coord3 (.inl k)) (DependsOnOneCoord.coord3 (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := indicator_and (flag_indicator_size_bound hS lc Q) (auxiliary_substitute_graph_table (hS.mask (some false)) lc
    (auxiliary_weight_predicate (a := fun y p => y (.inr p)) (fun _ => DependsOnOneCoord.coord3 _) (InThresholdInterval w c)))
  have hMaskNone := auxiliary_substitute_graph_table (hS.mask none) hDependsOne (auxiliary_pack_active_values
      (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
  have hMaskSome := indicator_forall fun b : Bool => auxiliary_substitute_graph_table (hS.mask (some b)) hDependsOne
      (auxiliary_pack_active_values (stageFactor (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
  have hMaskAll := vertex_product_size_bound hS hDependsOne v (y := fun y b r => y (.inl (.inr (.inl (e (b,
      r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _
  refine of_size_le (p1.mul (p2.mul (sum_aux_vars ((indicator_and hMaskNone hMaskSome).mul hMaskAll)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have hCardMulLe : (card squareCoords + 1) * (card StepIndex + 1) ≤ (card squareCoords + 1) * (Z * (σ + 2) ^ 3) :=
      Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 hCardMulLe ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card squareCoords) 1 U] at *
  omega
end Scheme2
end FourVertex
end
end AuxiliaryTheory.SignedSumProduct
