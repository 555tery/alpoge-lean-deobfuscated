/- Reading edition
Rewrites a triple form as a sum over packed parameters and states, then combines routing,
input, and stage checks to bound its representation cost.
-/

module

public import P.Auxiliary.P.PackedStageInputsAndRoutingChecks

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

namespace PackedStages
variable {𝓛 : LayeredLayout} {x c s α sc scale4 : ℕ}

def stepIndex (γ : 𝓛.ControlAssignment) (g : BinaryVector 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : WiringFamily 𝓛 x) (BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T →
    𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly)
    (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) (γ : 𝓛.ControlAssignment) (u : BinaryVector 𝓛.T →
        StateSequenceIndex 𝓛 → F) : LaurentPoly :=
  indicator2 (P.good (stepIndex γ)) * ((P.exists_routing (stepIndex γ)).outputConstraint γ (auxiliaryLatticeValues w) *
      (P.exists_routing (stepIndex γ)).routingConstraint 0 γ (endpointSlice 0 w) (stateAt u 0)) *
    (P.exists_routing (stepIndex γ)).routingConstraint 1 γ (endpointSlice 1 w) (stateAt u (.last _)) *
    ∏ c, BoundedWittIndex c fun g i => packInputs (P.exists_routing (stepIndex γ)) w γ u g (stageInputIndex c i)

def stateSequenceEquiv (𝓛 : LayeredLayout) : (BinaryVector 𝓛.T → StateSequenceIndex 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.CellAssignment) where
  toFun := stateAt
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_term_eq_triple_form (P : WiringFamily 𝓛 x) (BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T →
    𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly)
    (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) :
    ∑ b : BinaryVector 𝓛.T → ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛 → F, term P BoundedWittIndex w (fun g k =>
        b g (.inl k)) (fun g k => b g (.inr k)) =
      P.tripleForm (auxiliaryLatticeValues w) (fun c z a b => BoundedWittIndex c (join2 z a b)) (endpointSlice 0 w)
          (endpointSlice 1 w) := by
  rw [@sum_assignments_sum_type Val.empty2]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (stateSequenceEquiv 𝓛) _ _ fun u => ?_
  simp only [term, packed_stage_eq_join]
  rfl

def RoutingDataFamilyBound (𝓛 : LayeredLayout) (x sc scale4 : ℕ) : Prop :=
  @hasFamilySizeWithAdvice Val.empty2 _ _ _ sc scale4 fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T →
      Fin 𝓛.k₀ ⊕ RoutingDataIndex 𝓛 → F) =>
    indicator2 (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = assembleBits (P.exists_routing fun g k => y g (.inl k)))

lemma routing_data_eq_iff {p : Wiring 𝓛} {y : BinaryVector 𝓛.T → RoutingDataIndex 𝓛 → F} : y = assembleBits p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.layerGateVars c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.change_support_weight_bound (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = indicator2 (p.layerOf (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma empty_le (V : Val) : Val.empty2.Le V := fun t => Empty.elim t

variable [V : Val] {BoundedWittIndex : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.LayerInputIndex ⊕ Bool × 𝓛.RestIndex → F) → LaurentPoly}

lemma term_family_bound (hc : RoutingDataFamilyBound 𝓛 x sc scale4) (hn : 𝓛.HasRoutingCircuit c) (hb :
    𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, hasSizeWithAdvice s α (BoundedWittIndex c)) :
    hasFamilySizeWithAdvice (card (RoutingDataIndex 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale) +
        2 * (c * card 𝓛.Cell2 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (scale4 + (𝓛.H + 1) * α)
      fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 ⊕ ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛 →
          F) => term P BoundedWittIndex (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨hExists4, hAuxRule, hAuxValue⟩ := exists_auxiliary_value_check (𝓛 := 𝓛)
  obtain ⟨hInit3, l1, hLeftEndpoint⟩ := exists_endpoint_routing_check hn hb 0 0
  obtain ⟨rightRoute, r1, r2⟩ := exists_endpoint_routing_check hn hb 1 (.last _)
  have layerGateVars := (hasFamilySizeWithAdvice.lift' (empty_le V) hc).reindex2
    (κ := PackedInputIndex 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := hasFamilySizeWithAdvice.abelianProd fun c => ((hB c).weightedColumnBlocks fun _ : WiringFamily 𝓛 x =>
      ()).reindex2 (stageInputIndex c)
  have hGateProductSize := layerGateVars.mul ((hasFamilySizeWithAdvice.of_dist_le2 (local_rules.mul
      (local_rules.mul hAuxRule l1) r1)).mul cells)
  refine (hasFamilySizeWithAdvice.elim hGateProductSize (fun P y => assembleBits (P.exists_routing fun g k =>
      y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = assembleBits (P.exists_routing fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (assembleBits (P.exists_routing fun g k => y g (.inr (.inl (.inl k)))) g)) =
        packInputs (P.exists_routing (stepIndex fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (stepIndex fun g k => y g (.inr (.inl k))) := hg
    rw [bool_indicator_of_true ⟨hg, rfl⟩, bool_indicator_of_true rfl, term, bool_indicator_of_true hg', e,
        hAuxValue, hLeftEndpoint _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [bool_indicator_of_false hg, zero_mul]
    by_cases h : b = assembleBits (P.exists_routing fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (stepIndex fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, bool_indicator_of_false hg']
      simp only [zero_mul, mul_zero]
    · rw [bool_indicator_of_false h, zero_mul]

lemma lattice_input_check_bound (𝓛 : LayeredLayout) : hasSizeWithAdvice (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) *
    (card 𝓛.Cell2 + 𝓛.layoutScale)) 𝓛.T
    fun y : BinaryVector 𝓛.T → 𝓛.Place2 ⊕ LatticeInputIndex 𝓛 → F =>
      indicator2 ((fun g k => y g (.inr k)) = fun g (k : LatticeInputIndex 𝓛) => 𝓛.wireValue (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((hasFamilySizeWithAdvice.lift' (empty_le V) (transpose_check_size_with_advice 𝓛.ε
      (𝓛.Cell2 ⊕ Fin 𝓛.layoutScale) fun _ => True)).reindex2
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => bool_indicator_congr ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [LayeredLayout.wireValue] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [LayeredLayout.wireValue] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma triple_form_family_bound (hc : RoutingDataFamilyBound 𝓛 x sc scale4) (hn : 𝓛.HasRoutingCircuit c) (hb :
    𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, hasSizeWithAdvice s α (BoundedWittIndex c)) :
    hasFamilySizeWithAdvice (card (LatticeInputIndex 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.Cell2 +
        𝓛.layoutScale) + (card (ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛) +
             (card (RoutingDataIndex 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale) + 2 * (c *
                 card 𝓛.Cell2 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (scale4 + (𝓛.H + 1) * α)) fun (P : WiringFamily 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.Place2 → F) =>
      P.tripleForm (fun a => 𝓛.wireValue y (a.1, .inr a.2)) (fun c z a b => BoundedWittIndex c (join2 z a b))
          (𝓛.cellsFromWires 0 y) (𝓛.cellsFromWires 1 y) := by
  have hFamilySize : hasFamilySizeWithAdvice _ _ fun (P : WiringFamily 𝓛 x) (w : BinaryVector 𝓛.T → LatticeInputIndex 𝓛 → F) =>
      P.tripleForm (auxiliaryLatticeValues w) (fun c z a b => BoundedWittIndex c (join2 z a b)) (endpointSlice 0 w) (endpointSlice 1 w) :=
    (term_family_bound hc hn hb hB).sum2.mono le_rfl le_rfl fun P w => sum_term_eq_triple_form P BoundedWittIndex w
  refine hasFamilySizeWithAdvice.elim (((lattice_input_check_bound 𝓛).weightedColumnBlocks fun _ =>
      ()).mul (hFamilySize.reindex2 (κ := 𝓛.Place2 ⊕ LatticeInputIndex 𝓛) .inr))
    (fun _ y g k => 𝓛.wireValue y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.wireValue y (g, k.1) k.2
  · subst h; rfl
  · rw [bool_indicator_of_false h, zero_mul, zero_mul]

omit V in
lemma routing_overhead_le {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (h6 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have hSuccPowFourLePowFive : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have hTLePowFive : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans hTLePowFive)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (h6.trans hTLePowFive)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) hSuccPowFourLePowFive).trans h7
  have hTenXLeTenXPowFour : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma lattice_overhead_le (W layoutScale baseScale2 firstRadius H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + layoutScale) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + layoutScale) + (baseScale2 + (firstRadius +
        layoutScale)) * (L * 2) + (H + 1 + 1) * (W * L) + firstRadius +
      L * 2 * (firstRadius + layoutScale) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) *
          (baseScale2 + (firstRadius + layoutScale))) := by
  have := Nat.mul_le_mul_left firstRadius hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (layoutScale * L), Nat.zero_le (baseScale2 * L), Nat.zero_le (firstRadius * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * layoutScale * L), Nat.zero_le (l * baseScale2 * L), Nat.zero_le (l * firstRadius * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma quadratic_base_le_power (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.GateVarIndex + 1) + (c + 1) * (card 𝓛.Cell2 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (LatticeInputIndex 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.Cell2 + 𝓛.layoutScale) +
        (card (ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛) +
        (card (RoutingDataIndex 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.firstRadius + 𝓛.layoutScale) +
        2 * (c * card 𝓛.Cell2 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.Cell2 + (𝓛.l + 2) * card 𝓛.AuxIndex) := by
  have h1 := routing_overhead_le (A := (𝓛.H + 1) * card 𝓛.GateVarIndex) h5 h6 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := lattice_overhead_le (card 𝓛.Cell2) 𝓛.layoutScale 𝓛.baseScale2 𝓛.firstRadius 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (LatticeInputIndex 𝓛) = (card 𝓛.Cell2 + 𝓛.layoutScale) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (ParameterInputIndex 𝓛 ⊕ StateSequenceIndex 𝓛) = 𝓛.k₀ + (𝓛.baseScale2 + (𝓛.firstRadius +
      𝓛.layoutScale)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.Cell2 * 2 ^ 𝓛.l) := by simp [pow_succ]
  have hLayerCard : card (RoutingDataIndex 𝓛) = (𝓛.H + 1) * card 𝓛.GateVarIndex + (card 𝓛.Cell2 * 𝓛.b + 𝓛.firstRadius) := by simp
  have hIndexCard : card 𝓛.AuxIndex = 𝓛.baseScale2 + (𝓛.firstRadius + 𝓛.layoutScale) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, hLayerCard, hIndexCard, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.Cell2)]
  omega

omit V in
lemma parameter_overhead_le {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end PackedStages

end
end AuxiliaryTheory.SignedSumProduct
