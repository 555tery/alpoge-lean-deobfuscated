/- Reading edition
Bounds the graph sizes of unmatched indicators, binary prefix counts, and routed box
inputs by tracking the input coordinates needed for each matching round.
-/

module

public import P.Auxiliary.G.GreedyMatchingToTaggedPermutation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J CodeBit L : Type} [Fintype J] [Fintype CodeBit] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : CodeBit ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def matchingDependencyBound (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev MatchingSnapshot (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma snapshot_check_size_bound {κ : Type} (ρ : J × (Bool ⊕ CodeBit) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (hWitness : ∀ j, DependsOnOneCoord (v · j)) (hu : DependsOnOneCoord u) (ψ : MatchingSnapshot D →
        F) : hasSizeBound (8 * 2 ^ matchingDependencyBound D) fun z => indicator2 (z o =
      ψ ((selectedAt g (hasActiveRole fun p => z (ρ p)) D y, fun s => v z ((permutationWithLastIdentity g D s)⁻¹ y)),
          hasActiveRole (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, DependsOnOneCoord f → DependsOnAtMost 1 f := fun ⟨i, φ, h⟩ => funext h ▸ DependsOnAtMost.one2 i φ
  have t : ∀ j, DependsOnAtMost 2 fun z : κ → F => hasActiveRole (fun p => z (ρ p)) j := fun j =>
      (DependsOnAtMost.coord3 _).eq_zero_of_zsmul_eq_zero (.coord3 _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (role_survival_dependency_bound g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have hFixes := dependency_bound_family fun s => (f s ((permutationWithLastIdentity g D s)⁻¹ y)).eq_zero_of_zsmul_eq_zero
      (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (hFixes.eq_zero_of_zsmul_eq_zero (dependency_bound_family fun s =>
      l (hWitness ((permutationWithLastIdentity g D s)⁻¹ y))) Prod.mk).eq_zero_of_zsmul_eq_zero
    ((t y).eq_zero_of_zsmul_eq_zero ((l (hWitness y)).eq_zero_of_zsmul_eq_zero (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact circuit_of_bounded_formula (((DependsOnAtMost.coord3 o).eq_zero_of_zsmul_eq_zero view fun a b =>
      indicator2 (a = b)).mono (by simp [matchingDependencyBound]; omega))

def MatchingSnapshot.toFinsupp2 {D : ℕ} (b : Bool) (p : MatchingSnapshot D) : Prop := cond b (p.1.1 (.last D))
    (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def MatchingSnapshot.routedValue {D : ℕ} (b : Bool) (p : MatchingSnapshot D) : F :=
    cond b (indicator2 (p.2.1 true) * p.2.2.1) (selectionMatrix p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ CodeBit) → ι) (ρ' : J × L → ι)

lemma unmatched_graph_size_bound : hasGraphSizeBound (card (Bool × J) * (8 * 2 ^ matchingDependencyBound D))
    fun (z : ι → F) (p : Bool × J) => indicator2 (toFinsupp2 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.empty2
  exact congr_fun2 (indicator_forall fun p : Bool × J => snapshot_check_size_bound g D (fun p =>
      .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => indicator2 (u.toFinsupp2 p.1)) fun z => bool_indicator_congr funext_iff

lemma prefix_count_bits_graph_size_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) : hasGraphSizeBound (card Bool *
    ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => binaryDecode n (height_bound_of_offdiag (fun j =>
        z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.empty2
  refine congr_fun2 (indicator_forall fun b => prefix_count_circuit (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .coord3 _) fun _ _ => .coord3 _) fun z => bool_indicator_congr ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact binaryEncode_binaryDecode ((card_le_univ _).trans_lt hk),
    fun h => congrFun (eq_binaryDecode_of_encode_eq h)⟩

def routedBoxInput (c : J × (Bool ⊕ CodeBit) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : BoxInputIndex (t + 1) L → F :=
  Sum.elim (permutationTags g D e₄ e₅ c ν j) fun p => routedValue g D c (fun y => z (y, p.2)) p.1 j

lemma routed_inputs_graph_size_bound (r : Bool → J → Fin n → ι) : hasGraphSizeBound (card (J × BoxInputIndex (t +
    1) L) * (8 * 2 ^ matchingDependencyBound D))
    fun (z : ι → F) (p : J × BoxInputIndex (t + 1) L) =>
      routedBoxInput g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.empty2
  let κ := ι ⊕ J × BoxInputIndex (t + 1) L
  refine congr_fun2 (indicator_forall ?_) fun z => bool_indicator_congr funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact snapshot_check_size_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => indicator2 (u.2.1 true ∨ u.toFinsupp2 true)
  · refine i.cases (snapshot_check_size_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => indicator2 (u.toFinsupp2 b)) fun j => ?_
    exact snapshot_check_size_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => dependsOnOneCoord_extend e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (dependsOnOneCoord_extend e₅ (fun i =>
          Sum.inl (r b y i)) j)
      fun u => if u.toFinsupp2 b then u.2.2.2 else u.routedValue b
  · exact snapshot_check_size_bound g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .coord3 (.inl (ρ' (y, i.2)))) (.const 0)
      (MatchingSnapshot.routedValue i.1)

lemma size_bound_subst_routed_box_input [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × BoxInputIndex (t + 1) L →
    F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (card J * (50 * 2 ^ matchingDependencyBound D * (n + card (BoxInputIndex (t + 1) L) + 1)) +
        s) fun z : ι → F => Φ (Sum.elim z fun p =>
      routedBoxInput g D e₄ e₅ (fun p => z (ρ p)) (unmatchedRankBits g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (unmatched_graph_size_bound g D ρ).use ((prefix_count_bits_graph_size_bound hk Sum.inr).use
    ((routed_inputs_graph_size_bound g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (reindex_vars h (Sum.map (fun i => .inl (.inl i)) id))))
  refine of_size_le (congr_fun2 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, indicator_eq_one_iff]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have hOneLePow : 1 ≤ 2 ^ matchingDependencyBound D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ matchingDependencyBound D = a, card (BoxInputIndex (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hOneLePow
    ring_nf
    omega

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
