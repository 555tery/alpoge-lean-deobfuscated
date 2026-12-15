/- Reading edition
Reindexes assignments over 2^l coordinates and splits a square-consistency hypothesis into
bounded row operators, building a row gadget whose components satisfy degree and size
bounds linear in s plus 2^l.
-/

module

public import P.Auxiliary.F.FourVertexTensorFactorization

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : GadgetParams}

def flattenAssignment (e : Fin (2 ^ l) ≃ BinaryVector l) (a : VertexInputIndex → LatticeExpression l) :
    Fin (2 ^ l) ⊕ BlockCoordinate 4 (2 ^ l) ⊕ Bool × BlockCoordinate (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_fin_pow_eq_sum_cube (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin (2 ^ l) → F) → LaurentPoly) :
    ∑ θ, f θ = ∑ θ : LatticeExpression l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_block_assignments_eq_sum_lattice (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin 4 →
    BlockCoordinate (4 + 1) (2 ^ l) → F) → LaurentPoly) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → LatticeExpression l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma exists_split_operators (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (G : Bool → (Fin 4 → Fin 4 →
        LatticeExpression l) → LaurentPoly),
      (∀ c v, IsBoundedCubeFunction D j s (A c v)) ∧ (∀ b, IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 →
          LatticeExpression l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, IsSplitGadget D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, fourVertexContraction (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, n746359, hFamilySpec, cls, zero, degree_blockSum_ge⟩ := h
  let e : Fin (2 ^ l) ≃ BinaryVector l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → LatticeExpression l) → Fin 4 × BlockCoordinate 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (flattenAssignment e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => n746359 ..⟩,
    fun b => ⟨reindex_vars (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(degree_blockSum_ge _).f670928 (some b), hFamilySpec ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => flattenAssignment e fun i k => x (i,
      k)) (by rintro (_ | _ | _) <;> exact DependsOnOneCoord.coord3 _)
  · simpa [flattenAssignment] using zero c v _ k b (q, e.symm i) hq
  · convert degree_blockSum_ge (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [fourVertexEvaluation, Option.elim_none, fourVertexContraction, sum_fin_pow_eq_sum_cube e,
          sum_block_assignments_eq_sum_lattice e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def isActiveSlot (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_active_options (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, isActiveSlot hi p.2} = card (Fin (sideSharedArity hi (.inl hi))) := by
  unfold isActiveSlot
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [sideSharedArity]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [sideSharedArity]

lemma exists_two_row_operators (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (G : Bool → (Fin 4 → Fin 4 →
        LatticeExpression l) → LaurentPoly),
      (∀ hi v, IsBoundedCubeFunction D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 → LatticeExpression l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ isActiveSlot hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, IsSplitGadget D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (fourVertexContraction (B false) x + fourVertexContraction (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, degree_blockSum_ge⟩ := exists_split_operators h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (IsBoundedCubeFunction.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [isActiveSlot, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : fourVertexContraction (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4,
      fourVertexContraction (A c.castSucc) x := by
      simp only [fourVertexContraction]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prod_sum_eq_sum_prod_of_unique_index _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert degree_blockSum_ge x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem exists_row_gadget (h : HasFourVertexRepresentation D j p 4 (2 ^ l) s) :
    ∃ A : SideFactorFamily (LatticeExpression l), IsEqualityFactorization D j p A ∧ ∀ row st side,
        IsBoundedCubeFunction D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, degree_blockSum_ge⟩ := exists_two_row_operators h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => HasBoundedSideFactorization.cut2 (hB hi) (isActiveSlot hi) (zero hi) (card_active_options hi)
  have hRowBound : ∀ row st, HasBoundedSideFactorization D j (1000 * (s + 2 ^ l)) row (Fin (sideSharedArity row st))
      (Sum.elim (fun hi => fourVertexContraction (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : sideSharedArity hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (HasBoundedSideFactorization.of_bounded_tensor_card_eight (good hi).combinedTensor
            (by simp [sideSharedArity, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (HasBoundedSideFactorization.of_bounded_tensor_card_eight (hG b) (by simp [sideSharedArity])).mono (by omega)
  choose A h1 h2 using hRowBound
  exact ⟨A, ⟨Sum.elim (fun hi => fourVertexContraction (B hi)) G, degree_blockSum_ge, h2⟩, h1⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
