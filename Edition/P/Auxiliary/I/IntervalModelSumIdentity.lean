/- Reading edition
Defines an interval model polynomial over regrouped auxiliary variables and combines
summation reindexing with gadget circuit bounds to prove its sum equals a
budget-constrained product and admits a small circuit.
-/

module

public import P.Auxiliary.A.AuxiliaryConstraintsAndFiberWeights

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

section vars
variable (Q B R X CodeBit ProductIndex AuxInput GateInput : Type)
abbrev AuxVar := Q × R ⊕ Q × (Bool ⊕ CodeBit) ⊕ B × (Bool ⊕ CodeBit) ⊕ B × (R ⊕ X) ⊕ Q × ProductIndex × GateInput
    ⊕ B × AuxInput × GateInput
abbrev CoordIndex := Q × X ⊕ AuxVar Q B R X CodeBit ProductIndex AuxInput GateInput
variable {Q B R X CodeBit ProductIndex AuxInput GateInput}
def inputVar (q : Q) : R ⊕ X → CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput := Sum.elim (fun r =>
    .inr (.inl (q, r))) fun i => .inl (q, i)
def queryTagVar (q : Q) (t : Bool ⊕ CodeBit) : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput := .inr (.inr (.inl (q, t)))
def blockTagVar (b : B) (t : Bool ⊕ CodeBit) : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput :=
    .inr (.inr (.inr (.inl (b, t))))
def blockInputVar (b : B) (i : R ⊕ X) : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput :=
    .inr (.inr (.inr (.inr (.inl (b, i)))))
def queryGateVar (q : Q) (i : ProductIndex × GateInput) : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput :=
    .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def blockGateVar (b : B) (i : AuxInput × GateInput) : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput :=
    .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def gatherAt {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BinaryVector T → ι → F) (j : BinaryVector T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X CodeBit ProductIndex AuxInput GateInput N : Type} {T : ℕ}

def portValue (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma extendInput_injective [Val] (e : R ↪ N) : (portValue (X := X) e).Injective := fun p p' h => by
  have h1 := (extend_zero_eq_iff e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma dependsOnOneCoord_extendInput [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    DependsOnOneCoord fun z : ι → F => portValue e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact dependsOnOneCoord_extend e (fun r => v (.inl r)) n
  | inr i => exact DependsOnOneCoord.coord3 _

def outputMatrix (e : R ↪ N) (z : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) :
    (Q ⊕ B) × ((Bool ⊕ CodeBit) ⊕ N ⊕ X) ⊕ (Q × ProductIndex ⊕ B × AuxInput) × GateInput → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (queryTagVar q t)) (portValue e fun i => z (inputVar q i)) p.2)
      fun b => Sum.elim (fun t => z (blockTagVar b t)) (portValue e fun i => z (blockInputVar b i)) p.2)
    fun p => p.1.elim (fun q => z (queryGateVar q.1 (q.2, p.2))) fun b => z (blockGateVar b.1 (b.2, p.2))
lemma dependsOnOneCoord_regroup [Val] (e : R ↪ N) (k) : DependsOnOneCoord fun z :
    CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F => outputMatrix e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact DependsOnOneCoord.coord3 _
  · exact haveI : Nonempty (CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput) :=
      ⟨queryTagVar q (.inl true)⟩; dependsOnOneCoord_extendInput e (inputVar q) n
  · exact DependsOnOneCoord.coord3 _
  · exact haveI : Nonempty (CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput) :=
      ⟨blockTagVar b (.inl true)⟩; dependsOnOneCoord_extendInput e (blockInputVar b) n
  · exact DependsOnOneCoord.coord3 _
  · exact DependsOnOneCoord.coord3 _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype CodeBit] [Fintype ProductIndex]
    [Fintype AuxInput] [Fintype GateInput]

def prodRows {ProductIndex : Type} [Fintype ProductIndex] (E : (GateInput → F) → LaurentPoly) (w :
    ProductIndex × GateInput → F) : LaurentPoly := ∏ j, E fun i => w (j, i)

lemma both_prodGates_eq (e : R ↪ N) (E : (GateInput → F) → LaurentPoly) (z : BinaryVector T →
    CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) :
    both globalFlaggedConsistency (prodGates E) (fun g => outputMatrix e (z g)) =
      indicator2 (RankMatching (gatherAt queryTagVar z) (gatherAt blockTagVar z) (fun j =>
          portValue e (gatherAt inputVar z j)) fun j => portValue e (gatherAt blockInputVar z j)) *
        ((∏ j, prodRows E (gatherAt queryGateVar z j)) * ∏ j, prodRows E (gatherAt blockGateVar z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (BinaryVector T) Q B).symm
    rw [globalFlaggedConsistency, pairing_indicator_eq, taggedPairing_iff_on_components (I := fun _ : Unit =>
        BinaryVector T × Q ⊕ BinaryVector T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, RankMatching]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodGates, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def intervalFactor (cd : ℕ → CodeBit → F) (component2 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ :
    ((R ⊕ X) ⊕ ProductIndex × GateInput → F) → LaurentPoly)
    (R₁ : ((R ⊕ X) ⊕ AuxInput × GateInput → F) → LaurentPoly) (z : BinaryVector T →
        CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) : LaurentPoly :=
  indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (fun r => gatherAt inputVar z q (.inl r)) j ≤ σ) *
    combinedTensor cd R₀ R₁ (fun q => ¬ Good σ₁ component2 fun r => gatherAt inputVar z q (.inl r))
        (gatherAt inputVar z) (gatherAt queryTagVar z) (gatherAt blockTagVar z) (gatherAt blockInputVar z)
      (gatherAt queryGateVar z) (gatherAt blockGateVar z)

variable {cd : ℕ → CodeBit → F} {component2 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ :
    ((R ⊕ X) ⊕ ProductIndex × GateInput → F) → LaurentPoly}
  {R₁ : ((R ⊕ X) ⊕ AuxInput × GateInput → F) → LaurentPoly}

lemma isSign_intervalModel (h₀ : ∀ x, IsSign (R₀ x)) (h₁ : ∀ x, IsSign (R₁ x)) (z : BinaryVector T →
    CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) :
    IsSign (intervalFactor cd component2 σ σ₁ R₀ R₁ z) :=
  (IsSign.indicator2 _).mul ((IsSign.indicator2 _).mul ((IsSign.abelianProd fun _ =>
      (IsSign.indicator2 _).mul ((IsSign.indicator2 _).ite_guard (h₀ _))).mul
    (IsSign.abelianProd fun _ => (h₁ _).ite_guard (IsSign.indicator2 _))))

lemma sum_split_assignments {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → LaurentPoly) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_assignments_sum_type, sum_curry_prod]

theorem sum_intervalModel_eq (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤
    σ₁ * card (BinaryVector T × B))
    (hcd : ∀ a < card (BinaryVector T × B), ∀ b < card (BinaryVector T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (GateInput → F) → LaurentPoly} (hE : E 0 = 1) {V : (R → F) → (X → F) → LaurentPoly}
    (h₀ : ∀ κ, Good σ₁ component2 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * prodRows E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * prodRows E w) (x : BinaryVector T → Q × X → F) :
    ∑ u : BinaryVector T → AuxVar Q B R X CodeBit ProductIndex AuxInput GateInput →
        F, intervalFactor cd component2 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both globalFlaggedConsistency (prodGates E) (fun g => outputMatrix e (Sum.elim (x g) (u g))) =
      ∑ κ : BinaryVector T × Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ) * ∏ q,
          V (κ q) fun i => x q.1 (q.2, i) := by
  have hZeroInputEqOne : ∀ (ProductIndex : Type) [Fintype ProductIndex], prodRows E (0 : ProductIndex × GateInput →
      F) = 1 := fun ProductIndex _ => prod_eq_one fun _ _ => hE
  simp only [both_prodGates_eq, sum_split_assignments, sum_curry_prod (X := BinaryVector T) (S := B) (Λ := AuxInput × GateInput)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : BinaryVector T → _ → F, gatherAt inputVar (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      BinaryVector T → CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) = fun q =>
          Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [intervalFactor, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ σ
  swap
  · simp only [bool_indicator_of_false hκ, zero_mul]
  congr 1
  refine (sum_combinedTensor_eq_product (count_growth_failures_le hl hσ hκ) hcd R₀ R₁ (hZeroInputEqOne ProductIndex)
      (hZeroInputEqOne AuxInput) (extendInput_injective e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem intervalModel_circuit_bound {w x s₀ s₁ : ℕ} (hl : ∀ r j, component2 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : CodeBit ≃ Fin w)
    (h₀ : hasPlainSizeBound s₀ R₀) (h₁ : hasPlainSizeBound s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    hasSizeWithAdvice (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (ProductIndex × GateInput) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (AuxInput × GateInput)))))) (x * T ^ 2)
      (intervalFactor (T := T) (Q := Q) (B := B) (centeredMatrixOfCode e) component2 σ σ₁ R₀ R₁) := by
  have hw' : card CodeBit = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have finalCost : ∀ (I : Type) [Fintype I], card (BinaryVector T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : hasPlainSizeBound (x * 2 ^ T) fun y : BinaryVector T × ((Q ⊕ B) × (Bool ⊕ CodeBit)) → F =>
      indicator2 (IsIntervalEncoding (centeredMatrixOfCode e) (fun (j : BinaryVector T × Q) t => y (j.1, .inl j.2, t))
        fun (j : BinaryVector T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.empty2
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact congr_fun2 representable_one fun y => bool_indicator_of_true ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine of_size_le (auxiliary_binary_code_relation e ?_ ?_ (fun _ _ => DependsOnOneCoord.coord3 _) fun _ _ =>
        DependsOnOneCoord.coord3 _) ?_
    · rw [finalCost, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [finalCost, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [finalCost, finalCost, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (hasFamilySizeWithAdvice.basis2 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).reindex2 (κ := CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput) fun p =>
        p.1.elim queryTagVar blockTagVar p.2
  have c2 : hasSizeBound (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (ProductIndex × GateInput) + 10 * s₀)))
      fun z : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F => ∏ q, indicator2 (z (queryTagVar q (.inl true)) = 1 ↔
        ¬ Good σ₁ component2 fun r => z (inputVar q (.inl r))) *
        unselectedFactor R₀ (z (queryTagVar q (.inl true))) (fun i => z (inputVar q i)) fun i => z (queryGateVar q i) :=
            prod_uniform fun q => by
    have : Nonempty (CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput) := ⟨queryTagVar q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (auxiliary_growth_failure_iff hl (by rw [pow_succ]; omega) (fun _ => DependsOnOneCoord.coord3 _)
        (DependsOnOneCoord.coord3 _)).mul
      (auxiliary_eval_with_fixed_inputs h₀ (DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) fun _ =>
          DependsOnOneCoord.coord3 _)
  have hGateBound : hasSizeBound (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (AuxInput × GateInput))))
      fun z : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F => ∏ b,
        selectedFactor R₁ (z (blockTagVar b (.inl true))) (fun i => z (blockInputVar b i)) fun i =>
            z (blockGateVar b i) := prod_uniform fun b => by
    have : Nonempty (CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput) := ⟨blockTagVar b (.inl true)⟩
    exact auxiliary_eval_with_parameters h₁ (DependsOnOneCoord.coord3 _) (fun _ => DependsOnOneCoord.coord3 _) fun _ =>
        DependsOnOneCoord.coord3 _
  refine ((hasFamilySizeWithAdvice.of_dist_le2 (shifted_auxiliary_fiber_sum_bound (σ := σ) hl hR (κ :=
      fun (z : CoordIndex Q B R X CodeBit ProductIndex AuxInput GateInput → F) q r => z (inputVar q (.inl r)))
    fun _ _ => DependsOnOneCoord.coord3 _)).mul (c1.mul (hasFamilySizeWithAdvice.compare_of_coordinate_dependence
        (c2.mul hGateBound)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [intervalFactor, combinedTensor, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (BinaryVector T)))]
  rfl

end IntervalModel

open DecodeBudget IntervalModel in
theorem exists_layered_model [Val] {P : ProductExpansionParams} {k σ₁ nR T sizeFactor x : ℕ} {branchBound sz : Bool →
    ℕ} {X GateInput Q R : Type} [Fintype X] [Fintype GateInput]
    [Fintype Q] [Fintype R] {E : (GateInput → F) → LaurentPoly} {f : (X → F) → LaurentPoly} {component2 : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → LaurentPoly} (hV : boundedProductExpansion P k f component2 V) (hR : card R ≤ nR)
    (h : ∀ hundred_le_lam, ∃ expression : ((R ⊕ X) ⊕ Fin (branchBound hundred_le_lam) × GateInput → F) →
        LaurentPoly, hasPlainSizeBound (sz hundred_le_lam) expression ∧ (∀ x, IsSign (expression x)) ∧
      ∀ κ, hundred_le_lam = true ∨ Good σ₁ component2 κ → ∀ x,
        V κ x = ∑ w, expression (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (sizeFactor * 2 ^ T))
    (h3 : (card Q + sizeFactor + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FrameReduction P.Frame2 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + branchBound false * card GateInput + nR + (k + 1) * T) +
            sizeFactor * (sz true + branchBound true * card GateInput + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + branchBound false * card GateInput + 3 * T) + sizeFactor * (nR + card X +
                branchBound true * card GateInput + 3 * T)⟩
      (prodGates (T := T) (J := Q) f) (both (globalFlaggedConsistency (J := Q ⊕ Fin sizeFactor) (CodeBit :=
          Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodGates (J := Q × Fin (branchBound false) ⊕ Fin sizeFactor × Fin (branchBound true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left sizeFactor hR
  have finalCost : card (BinaryVector T × Fin sizeFactor) = sizeFactor * 2 ^ T := by simp [mul_comm]
  have hW : sizeFactor ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨AuxVar Q (Fin sizeFactor) R X (Fin T ⊕ Fin T) (Fin (branchBound false)) (Fin (branchBound true)) GateInput, inferInstance,
    intervalFactor (centeredMatrixOfCode finSumFinEquiv) component2 P.σ σ₁ R₀ R₁, outputMatrix e, ?_,
    (intervalModel_circuit_bound hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (isSign_intervalModel s₀ s₁ z).norm_from_zero_le, (isSign_intervalModel s₀ s₁ z).f670928⟩,
        dependsOnOneCoord_regroup e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left sizeFactor (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      branchBound false * card GateInput = u, branchBound true * card GateInput = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm sizeFactor, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BinaryVector T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : BinaryVector T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => IsSign.one2.f670928) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodGates, Fintype.prod_prod_type]
    · rw [sum_intervalModel_eq hV.1 (finalCost ▸ h2) (code_injective_of_lt _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [finalCost, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end AuxiliaryTheory.SignedSumProduct
