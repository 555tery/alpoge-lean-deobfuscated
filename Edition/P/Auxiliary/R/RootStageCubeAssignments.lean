/- Reading edition
Repackages template witnesses through an equivalence, sums root and stage vertex factors
over orbit labellings to recover the combined tensor, and bounds their cube input sizes.
-/

module

public import P.Auxiliary.T.TemplateFactorCostBounds
public import P.Auxiliary.P.PermutationExpansionContractionFramework

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G StepIndex IsPlaneNorm N : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm]
    [Fintype N] {κ σ R l β ld r : ℕ}
  (T : ControlTemplate H G IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε :
      StepIndex × N ≃ BinaryVector l) (v₀ : H) (i₀ : G)
  (e : LayeredLayout κ H StepIndex IsPlaneNorm ((Bool × Fin β) × N) (BinaryVector l)) (e' : H × Bool × Fin β ≃ Fin r)

def blockInput (x : H → Bool × Fin β → LatticeExpression l) (b : StepIndex) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def vertexFactor2 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → LatticeExpression l) : LaurentPoly :=
  indicator2 (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.exists_root_of_pow_eq e (a (.inr ((false, i₀), 0))) else 1) * T.branchSpace e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def activeBoolBitCount (κ : ℕ) (s : TriState) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → LatticeExpression l) : LaurentPoly :=
  indicator2 (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (indicator2 (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.combinedTensor fl κ s (blockInput ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def witnessEquiv : ((StepIndex → (H × G) × Fin ld × N → F) × (H × G → LatticeExpression l)) ≃ (H × G →
    Fin (ld + 1) → LatticeExpression l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma sum_root_factors_eq (h : IsTransitive fl) (x : H → Bool × Fin β → LatticeExpression l) :
    ∑ θ : H × G → Fin (ld + 1) → LatticeExpression l, ∏ v, vertexFactor2 T ε v₀ i₀ e v (Sum.elim (x v) fun q =>
        θ (incidentEdge2 fl v q.1) q.2) =
      T.combinedTensor fl κ none (blockInput ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (witnessEquiv ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [vertexFactor2, witnessEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [sum_orbit_constant_eq h i₀ fun v Θ => (if v = v₀ then T.exists_root_of_pow_eq e Θ else 1) * T.branchSpace e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (incidentEdge2 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma sum_stage_factors_eq (h : IsTransitive fl) (s : TriState) (x : H → Bool × Fin β → LatticeExpression l) :
    ∑ θ : H × G → Fin r → LatticeExpression l, ∏ v, activeBoolBitCount T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q =>
        θ (incidentEdge2 fl v q.1) q.2) =
      T.combinedTensor fl κ s (blockInput ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [activeBoolBitCount, Sum.elim_inl, Sum.elim_inr]
  rw [sum_orbit_constant_eq h i₀ fun v (Θ : Fin r → LatticeExpression l) => indicator2 (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.combinedTensor fl κ s (blockInput ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → LatticeExpression l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_boolIndicator, prod_ite_eq', mem_univ, ite_true, key, sum_indicator_eq_mul_right,
      Equiv.symm_apply_apply]

variable [Val] {T} (hd : hasSizeBound 1 T.checkPoly) (hWitness : ∀ v, hasSizeBound 1 (T.stepPoly v))
  (hF : SizeParams H G StepIndex IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma aux_space_ite {ι : Type} {s : ℕ} {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (p : Prop) [Decidable p] :
    hasSizeBound s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, representable_one]

include hd hWitness hF
lemma root_factor_cube_size (v : H) :
    hasCubeInputSize ((2 * card G + 1) * 2 ^ l + 400404 * scaleParameter (card StepIndex) R σ) (vertexFactor2 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BinaryVector l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine of_size_le ((indicator_forall fun p : Bool × G => circuit_indicator_eq (K := BinaryVector l) (fun _ =>
      DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _).mul
    ((aux_space_ite (root_factor_cost hd hF e fun _ => DependsOnOneCoord.coord3 _) _).mul
      (size_bound_branch_space hWitness hF e v (fun _ => DependsOnOneCoord.coord3 _) (fun _ _ =>
          DependsOnOneCoord.coord3 _) fun _ _ => DependsOnOneCoord.coord3 _))) (le_of_eq ?_)
  simp
  ring

lemma stage_factor_cube_size (t₀ : Fin β) (s : TriState) (v : H) :
    hasCubeInputSize ((2 * card G * r + 2 * β) * 2 ^ l + 402 * scaleParameter (card StepIndex) R σ)
        (activeBoolBitCount T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BinaryVector l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((indicator_forall fun p : Bool × G => indicator_forall fun t : Fin r => circuit_indicator_eq (K := BinaryVector l)
      (fun k => DependsOnOneCoord.coord3 (Sum.inr (p, t), k)) fun k => DependsOnOneCoord.coord3 (Sum.inr ((false, i₀), t), k)).mul
    ((indicator_forall fun t : Bool × Fin β => circuit_indicator_eq (K := BinaryVector l) (fun k =>
        DependsOnOneCoord.coord3 (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => DependsOnOneCoord.coord3 (Sum.inl t, k)).mul (aux_space_ite (combined_tensor_cost hd hWitness hF fl s (X :=
          fun a => blockInput ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => DependsOnOneCoord.coord3 _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [activeBoolBitCount, funext_iff (β := fun _ : Fin r => LatticeExpression l)]

include ε v₀ i₀ e in
lemma exists_cube_assignment {fl} (h : IsTransitive fl) (hβ : 0 < β) : ∃ A : DecodeBudget.TranslationFactorFamily
    (LatticeExpression l) H G β ld,
    (∀ (x : H → Bool × Fin β → LatticeExpression l) s, ∑ θ : H × G → Fin (DecodeBudget.translationEdgeArity
        (card H) β ld s) → LatticeExpression l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (incidentEdge2 fl v q.1) q.2) = T.combinedTensor fl κ s (blockInput ε x)) ∧
    ∀ s v, hasCubeInputSize ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * scaleParameter
        (card StepIndex) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => vertexFactor2 T ε v₀ i₀ e
    | some c => activeBoolBitCount T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [sum_root_factors_eq T ε v₀ i₀ e h x, sum_stage_factors_eq T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact of_size_le (root_factor_cube_size ε v₀ i₀ e hd hWitness hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact of_size_le (stage_factor_cube_size fl ε v₀ i₀ e' hd hWitness hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
