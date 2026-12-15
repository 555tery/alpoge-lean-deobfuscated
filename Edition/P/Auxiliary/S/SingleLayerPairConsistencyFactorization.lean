/- Reading edition
Builds single-layer names for pairing data, characterizes routed consistency, and factors
the pair-consistency indicator as a signed sum of products of layer indicators with
bounded complexity.
-/

module

public import P.Auxiliary.P.PairConsistencyGadgetSizes
public import P.Auxiliary.P.PairConsistencyUnderReindexing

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

variable {CodeBit Kv : Type} {η : ℕ}

abbrev PortIndex (η : ℕ) := BinaryVector η × BinaryVector η
abbrev BoxRow (η : ℕ) := BinaryVector η × F × BinaryVector η
lemma card_port_index : card (PortIndex η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_labeled_port : card (BoxRow η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def boxCoord (c : PortIndex η → Bool ⊕ CodeBit → F) (m : PortIndex η → BinaryVector η) (i : PortIndex η) : BoxRow η :=
    (i.1, pairLabel c i, m i)
def boxRowCode (c : PortIndex η → Bool ⊕ CodeBit → F) (m : PortIndex η → BinaryVector η) : BoxRow η → Option (Bool × Fin η) → F :=
  activeFiberValue (GroupAction2 c) (boxCoord c m) fun i => optionValOrOne (selectNameOrWord i.2 (lead c Prod.fst i))

lemma eq_of_active_box_coord_eq {c : PortIndex η → Bool ⊕ CodeBit → F} {m : PortIndex η → BinaryVector η} (h :
    EncodesPermutation c Prod.fst m) (i j : PortIndex η) (a : GroupAction2 c i)
    (b : GroupAction2 c j) (e : boxCoord c m i = boxCoord c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma single_layer_pairing_iff {V : Type} [Zero V] {c : PortIndex η → Bool ⊕ CodeBit → F} {m : PortIndex η →
    BinaryVector η} (h : hasOppositePairs c)
    (hm : ∀ i, GroupAction2 c i → m (partner c i) = m i) (hn : EncodesPermutation c Prod.fst m) (v : PortIndex η → V) (u : BoxRow η → V) :
    ((∀ s, boxRowCode c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BinaryVector η, TaggedPairing (fun n : BinaryVector η ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => boxRowCode c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => boxRowCode c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : BinaryVector η, TaggedPairing (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => boxRowCode c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => boxRowCode c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = activeFiberValue (GroupAction2 c) (boxCoord c m) v ∧ ∀ i, GroupAction2 c i → v i = v (partner c i) := by
  have fl : ∀ s, boxRowCode c m s none = 1 ↔ ∃ i, GroupAction2 c i ∧ boxCoord c m i = s := scatter_flag_eq_one_iff (r :=
      none) fun _ => rfl
  have hLeadEq : ∀ i, GroupAction2 c i → boxRowCode c m (boxCoord c m i) = optionValOrOne (selectNameOrWord i.2
      (lead c Prod.fst i)) := fun i a =>
    scatter_apply (eq_of_active_box_coord_eq hn) a
  rw [leader_pairing_iff h m Prod.fst Prod.fst, two_sided_pairing_iff (ac := GroupAction2 c) Prod.fst Prod.snd fun i =>
      (pairLabel c i, m i),
    eq_scatter_iff (eq_of_active_box_coord_eq hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (active_partner h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (active_partner h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [boxCoord, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (hLeadEq i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [boxCoord, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (hLeadEq i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype CodeBit] [Fintype Kv]

lemma exists_single_layer_names (hc : BucketColoringClaim) (CodeBit : Type) [Fintype CodeBit] (η : ℕ) : ∃ col :
    (PortIndex η → Bool ⊕ CodeBit → F) → PortIndex η → BinaryVector η,
    (∀ c, hasOppositePairs c → (∀ i, GroupAction2 c i → col c (partner c i) = col c i) ∧ EncodesPermutation c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → PortIndex η → Bool ⊕ CodeBit → F) (o : (ι → F) → BoxRow η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnOneCoord (c · j t)) → (∀ s t, DependsOnOneCoord (o · s t)) →
      hasSizeBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card CodeBit + η + 1) ^ 5) fun x => indicator2 (o x =
          boxRowCode (c x) (col (c x)) ∧ hasOppositePairs (c x)) := by
  have hIndexJ : card (PortIndex η) = 2 ^ (2 * η) := card_port_index
  obtain ⟨col, h1, h2⟩ := exists_coloring_of_claim hc (PortIndex η) CodeBit (Fin η) (σ := 2 * η) (η := η) hIndexJ.le (by omega)
  have h3 := fun c (h : hasOppositePairs c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, DependsOnOneCoord fun x : ι ⊕ Bool × PortIndex η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .coord3 _
  have hcOneCoord : ∀ j t, DependsOnOneCoord fun x : ι ⊕ Bool × PortIndex η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).reindex2 Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (h1 _ _ (fun _ =>
      Prod.fst) _ hcOneCoord (fun _ _ => .const _) (lb false))
    (auxSpace_isLeadOutput_bound (M := 3 * 2 ^ (2 * η)) (b := 9 * (card CodeBit + η + 1)) (component2 :=
        fun _ => Prod.fst) hcOneCoord (fun _ _ => .const _)
      (lb true) (card_port_index.le.trans (by omega)) hM (by simp; omega)))
    (auxSpace_isScatteredOutput_bound (M := 3 * 2 ^ (2 * η)) (b := 9 * (card CodeBit + η + 1))
      (ν := fun x => boxCoord (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => selectNameOrWord i.2 fun t => x (.inr (true, i, t))) packNameTriple (fun j => hcOneCoord j (.inl true))
      (fun j => dependsOnOneCoord_packNameTriple (fun _ => .const _) (hcOneCoord j _) (lb false j)) (fun j =>
          dependsOnOneCoord_selectName (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).reindex2 Sum.inl) ((congrArg₂ (· + ·) card_port_index card_labeled_port).le.trans
          (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, isLeadOutput_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, hAux⟩
      rw [e1, isScatteredOutput_iff packNameTriple_injective (eq_of_active_box_coord_eq (h3 _ h))] at hAux
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [boxRowCode, ← e2] using hAux
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (isScatteredOutput_iff packNameTriple_injective (eq_of_active_box_coord_eq (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (PortIndex η), hIndexJ, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card CodeBit + η + 2 * η + 1) ^ 5 ≤ (3 * (card CodeBit + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card CodeBit + η + 1) ^ 3 ≤ (card CodeBit + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card CodeBit + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card CodeBit + η + 1) ^ 5 = y, (card CodeBit + η + 1) ^ 3 = z, (card CodeBit + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev GadgetVars (η : ℕ) (Kv : Type) := BoxRow η × (Option (Bool × Fin η) ⊕ Kv)

def localPairingInput (x : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F) (p : Bool × BinaryVector η) :
    (BinaryVector η ⊕ F × BinaryVector η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (packPairData (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (packPairData (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma layer_restriction_one_coord (p n) : DependsOnOneCoord fun x : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv →
    F => localPairingInput x p n := by
  have : Nonempty (PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine dependsOnOneCoord_packPairData ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .coord3 _ | exact .const _

lemma exists_pair_consistency_factorization (hc : BucketColoringClaim) (CodeBit Kv : Type) [Fintype CodeBit] [Fintype Kv] (η : ℕ) :
    ∃ L : (PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F) → LaurentPoly,
      hasSizeBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card CodeBit + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, IsSign (L x)) ∧
      ∀ x, pairConsistencyIndicator x = ∑ a, L (Sum.elim x a) * ∏ p, pairConsistencyIndicator (localPairingInput (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := exists_single_layer_names hc CodeBit η
  refine ⟨_, of_size_le (indicator_and (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .coord3 _) fun _ _ => .coord3 _) (indicator_forall fun s : BoxRow η => indicator_forall fun k : Kv => atom_relation
      (.coord3 (.inr (s, .inl none))) (.coord3 (.inr (s, .inr k))) (.coord3 (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_labeled_port, mul_one]), fun x => IsSign.indicator2 _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, localPairingInput, Bool.cond_true, Bool.cond_false,
      pairConsistency_packPairData, prod_boolIndicator,
    indicator_mul, pair_consistency_indicator_eq x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : PortIndex η → Kv → F := fun i k => x (i, .inr k)
  refine (Carry2.sum_indicator_eq_mul (fun p => p.2.elim (boxRowCode c (col c) p.1) (activeFiberValue (GroupAction2 c)
      (boxCoord c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : hasOppositePairs c => single_layer_pairing_iff h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem pair_consistency_complexity (hc : BucketColoringClaim) (T η : ℕ) (Q J CodeBit Kv : Type) [Fintype Q]
    [Fintype J] [Fintype CodeBit] [Fintype Kv]
    (hIndexJ : card J ≤ 2 ^ (2 * η)) :
    ExactReduction (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card CodeBit + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card CodeBit + η + 1)) (flaggedConsistencyProduct (T := T) (Q :=
          Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (CodeBit := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp,
      hasFamilySizeWithAdvice.compare_of_coordinate_dependence representable_one,
      fun x => IsSign.abelianProd fun _ => IsSign.one2, fun p => isEmptyElim p.1.1, fun x => by simp [flaggedConsistencyProduct]⟩
  obtain ⟨L, l1, hLAux, hLBound⟩ := exists_pair_consistency_factorization hc CodeBit Kv η
  have H := ((blockProduct_reduction_mono_card (T := T) (Q := Q) (Kv := Kv) (hIndexJ.trans card_port_index.ge)
      (le_refl (card CodeBit))).trans
    (reduction_of_sum_prod_decomp localPairingInput l1 hLAux layer_restriction_one_coord hLBound)).trans
    (blockProduct_reduction_mono_card (Q := Q × Bool × BinaryVector η) (J' := Fin 3 × BinaryVector η) (BlockIndex2 :=
        Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card CodeBit + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card CodeBit + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_labeled_port]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card CodeBit = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
