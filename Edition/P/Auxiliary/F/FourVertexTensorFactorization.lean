/- Reading edition
Factors a four-vertex contraction into two side functions by separating internal and
shared variables, then bounds the side functions using their support restrictions.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework
public import P.Auxiliary.U.UniformWitnessesAboveCubicThreshold
public import P.Auxiliary.B.BoundedCubeFunctionOperations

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

section
variable {V K : Type} [CommRing K]

def assembleSideValues (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_eq_prod_sides (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (sideVertex row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, sideVertex] <;> ring

def orderedPairs (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma opposite_side_delta_at_edge (row sd b c : Bool) (cut int : Bool → V) :
    orderedPairs row cut int (sharedEdgeIndex (sideVertex row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_four_eq_sum_cut_internal [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (orderedPairs row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => orderedPairs row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (sharedEdgeIndex (sideVertex row false !t) !row),
    fun sd => u (sharedEdgeIndex (sideVertex row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [opposite_side_delta_at_edge]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_eq_sum_option_prod {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma exists_reindex_sum_of_support {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (eligible : O → Prop)
    (h : card {o // eligible o} = card M) : ∃ gatherAt : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ eligible o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (gatherAt o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : eligible o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : eligible o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra hNonzero
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : eligible o
    · simp [c]
    · simp [c, hf z hNonzero o c]

lemma prod_sum_eq_sum_prod_of_unique_index {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have hPhiZeroOffC : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (hPhiZeroOffC c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => hPhiZeroOffC c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → LatticeExpression l) → LaurentPoly}

def HasBoundedSideFactorization (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 →
    LatticeExpression l) → LaurentPoly) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → LatticeExpression l) → LaurentPoly, (∀ sd, IsBoundedCubeFunction D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (sideVertex row sd p.1) p.2) θ)

lemma HasBoundedSideFactorization.mono {s' : ℕ} (h : HasBoundedSideFactorization D j s row M ψ) (hs : s ≤ s') :
    HasBoundedSideFactorization D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma HasBoundedSideFactorization.combinedTensor (h : HasBoundedSideFactorization D j s row M ψ) :
    IsBoundedCubeFunction D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → LatticeExpression l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (sideVertex row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact IsCoordinateOrZero.coord3 _)
  exact ((IsBoundedCubeFunction.abelianProd side).sum2.mono (by simp)).congr fun a => h2 _

lemma HasBoundedSideFactorization.of_bounded_tensor_card_eight (h : IsBoundedCubeFunction D j s fun a : Fin 4 × Fin 4 →
    LatticeExpression l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    HasBoundedSideFactorization D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    assembleSideValues row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (indicator2 (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => IsCoordinateOrZero.coord3 _).mono (by omega)
    · exact (IsBoundedCubeFunction.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indicator_eq_mul_right]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, assembleSideValues, sideVertex]

abbrev VertexInputIndex := Option (Fin 4 ⊕ Bool × Fin 5)
def evaluate2 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : VertexInputIndex → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def fourVertexContraction (B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (x : Fin 4 →
    Fin 4 → LatticeExpression l) : LaurentPoly :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → LatticeExpression l, ∏ v, B v (evaluate2 θ (x v) fun c => u (sharedEdgeIndex v c))

def sideContraction (B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly) (row sd : Bool) (x :
    Bool × Fin 4 → LatticeExpression l)
    (z : Option (Bool × Fin 5) → LatticeExpression l) : LaurentPoly :=
  ∑ i : Fin 5 → LatticeExpression l, ∏ b, B (sideVertex row sd b)
    (evaluate2 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (VertexInputIndex → LatticeExpression l) → LaurentPoly}

omit [Val] in
lemma four_vertex_eq_sum_prod_sides (row : Bool) (x : Fin 4 → Fin 4 → LatticeExpression l) :
    fourVertexContraction B x = ∑ z, ∏ sd, sideContraction B row sd (fun p => x (sideVertex row sd p.1) p.2) z := by
  simp only [fourVertexContraction, sum_four_eq_sum_cut_internal row, prod_four_eq_prod_sides row, opposite_side_delta_at_edge]
  exact (sum_eq_sum_option_prod _).trans (sum_congr rfl fun z _ => sum_prod_pi fun sd (i : Fin 5 → LatticeExpression l) =>
    ∏ b, B (sideVertex row sd b) (evaluate2 (z none) (x (sideVertex row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma side_contraction_bound (hB : ∀ v, IsBoundedCubeFunction D j s (B v)) (gatherAt : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    IsBoundedCubeFunction D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → LatticeExpression l =>
      sideContraction B row sd (fun p => a (.inl p)) fun o => (gatherAt o).elim 0 fun m => a (.inr m) := by
  have hRowComp := fun b => (hB (sideVertex row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => evaluate2 ((gatherAt none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (gatherAt (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact IsCoordinateOrZero.opt _ _
      · exact IsCoordinateOrZero.coord3 _
      · by_cases e : c = row <;> simp only [evaluate2, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [IsCoordinateOrZero.coord3 _, IsCoordinateOrZero.opt _ _])
  exact ((IsBoundedCubeFunction.abelianProd hRowComp).sum2.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma shared_input_zero_off_support {isActiveSlot : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ isActiveSlot q →
    y (some (.inr (!row, q))) = 0)
    {x z} (h : sideContraction B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ isActiveSlot q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [evaluate2] using this

lemma HasBoundedSideFactorization.cut2 (hB : ∀ v, IsBoundedCubeFunction D j s (B v)) (isActiveSlot : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ isActiveSlot q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, isActiveSlot p.2} = card M) :
    HasBoundedSideFactorization D j (5 * 2 ^ l + 2 * s) row M (fourVertexContraction B) := by
  obtain ⟨gatherAt, hrd⟩ := exists_reindex_sum_of_support (V := LatticeExpression l) (K := LaurentPoly) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, isActiveSlot p.2) (by convert hM)
  refine ⟨_, side_contraction_bound hB gatherAt row, fun x => ?_⟩
  rw [four_vertex_eq_sum_prod_sides row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact shared_input_zero_off_support h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
