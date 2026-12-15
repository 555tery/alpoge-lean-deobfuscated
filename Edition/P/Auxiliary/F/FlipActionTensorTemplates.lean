/- Reading edition
Defines templates with a decoder factor and per-vertex factors combined over a flip
action, relates root and vertex factors to the combined tensor, and collapses sums over
orbit-constant labellings.
-/

module

public import P.Auxiliary.A.AdmissibleFlagCountEncoding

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

variable {H G StepIndex IsPlaneNorm L Y P : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm]
    [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def incidentEdge2 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure ControlTemplate (H G IsPlaneNorm L Y : Type) where
  checkPoly : ((TriBits ⊕ IsPlaneNorm) ⊕ H × L → F) → LaurentPoly
  stepPoly : H → ((TriBits ⊕ IsPlaneNorm) ⊕ L ⊕ (Bool × G) × Y → F) → LaurentPoly
  good : ∀ c y, c fail ≠ 1 → checkPoly (Sum.elim c y) = 1

variable (T : ControlTemplate H G IsPlaneNorm L Y) (fl : G → Equiv.Perm H)

def ControlTemplate.matrixBlock (c : TriBits ⊕ IsPlaneNorm → F) (x : H × L → F) (u : (H × G) × Y → F) : LaurentPoly :=
  T.checkPoly (Sum.elim c x) * ∏ v, T.stepPoly v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (incidentEdge2 fl v p.1, p.2)))
def ControlTemplate.combinedTensor (κ : ℕ) (s : TriState) (X : StepIndex → H × L → F) : LaurentPoly :=
  ∑ c : StepIndex → TriBits ⊕ IsPlaneNorm → F, indicator2 (AdmissibleFlags κ s c) * ∏ b, ∑ u, T.matrixBlock fl (c b) (X b) u

def ControlTemplate.slotCompression (c : StepIndex → TriBits ⊕ IsPlaneNorm → F) (sl : Fin (2 * κ) → H × L → F) : LaurentPoly :=
  ∑ y : StepIndex × H × L → F, indicator2 ((∀ q : StepIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = valueAtRank (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.checkPoly (Sum.elim (c b) fun p => y (b, p))

lemma ControlTemplate.slot_compression_eq {c : StepIndex → TriBits ⊕ IsPlaneNorm → F} (h : AdmissibleFlags κ none c)
    (X : StepIndex → H × L → F) :
    T.slotCompression (κ := κ) c (fun i => valueAtRank (fun b => c b fail = 1) X i) = ∏ b, T.checkPoly (Sum.elim (c b) (X b)) := by
  let := Val.empty2
  let y₀ : StepIndex × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : StepIndex × H × L → F, ((∀ q : StepIndex × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      valueAtRank (fun b => c b fail = 1) X i = valueAtRank (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : growthRate (fun b => c b fail = 1) q.1 < 2 * κ :=
          (rank_lt_card (S := fun b => c b fail = 1) hq).trans_le (by convert h.fail_count_le)
        have := h2 ⟨_, hlt⟩
        rw [compact_at_rank (S := fun b => c b fail = 1) hq, compact_at_rank (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold valueAtRank
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [ControlTemplate.slotCompression, key, sum_indicator_eq_mul_right]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev LayeredLayout (κ : ℕ) (H StepIndex IsPlaneNorm L P : Type) := StepIndex × (TriBits ⊕ IsPlaneNorm) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : LayeredLayout κ H StepIndex IsPlaneNorm L P)
def ControlTemplate.exists_root_of_pow_eq (Θ : P → F) : LaurentPoly :=
  indicator2 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (indicator2 (AdmissibleFlags κ none fun b k => Θ (e (.inl (b, k)))) *
    T.slotCompression (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def ControlTemplate.branchSpace (v : H) (Θ : P → F) (x : StepIndex → L → F) (w : StepIndex → (Bool × G) × Y → F) : LaurentPoly :=
  indicator2 (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = valueAtRank (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.stepPoly v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma ControlTemplate.ring (X : StepIndex → H × L → F) :
    ∑ u : StepIndex → (H × G) × Y → F, ∑ Θ : P → F, T.exists_root_of_pow_eq e Θ *
      ∏ v, T.branchSpace e v Θ (fun b l => X b (v, l)) (fun b p => u b (incidentEdge2 fl v p.1, p.2)) = T.combinedTensor fl κ none X := by
  rw [sum_comm]
  let Φ : (StepIndex × (TriBits ⊕ IsPlaneNorm) ⊕ Fin (2 * κ) × H × L → F) → LaurentPoly := fun a =>
    indicator2 (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = valueAtRank (fun b => a (.inl (b, fail)) = 1) X i) *
      (indicator2 (AdmissibleFlags κ none fun b k => a (.inl (b, k))) * T.slotCompression (fun b k =>
          a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : StepIndex → (H × G) × Y → F, ∏ b, ∏ v, T.stepPoly v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (incidentEdge2 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : StepIndex → (H × G) × Y → F, T.exists_root_of_pow_eq e Θ *
      ∏ v, T.branchSpace e v Θ (fun b l => X b (v, l)) (fun b p => u b (incidentEdge2 fl v p.1, p.2)) =
      indicator2 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [ControlTemplate.exists_root_of_pow_eq, ControlTemplate.branchSpace, Φ, prod_mul_distrib, prod_boolIndicator, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, bool_indicator_congr (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = valueAtRank (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : StepIndex → Prop) i v l, valueAtRank S (fun b l => X b (v, l)) i l = valueAtRank S X i (v, l) := fun S i v l => by
        unfold valueAtRank; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_indicator_injective_extend 0 e e.injective Φ, sum_sum_type_fun, ControlTemplate.combinedTensor, ← sum_uncurry]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_uncurry fun sl : Fin (2 * κ) → H × L → F => indicator2 (∀ i : Fin (2 * κ), sl i =
    valueAtRank (fun b => c (b, fail) = 1) X i) * (indicator2 (AdmissibleFlags κ none fun b k => c (b,
        k)) * T.slotCompression (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => valueAtRank (fun b => c (b, fail) = 1) X i), sum_indicator_eq_mul_right]
  by_cases hc : AdmissibleFlags κ none fun b k => c (b, k)
  · rw [T.slot_compression_eq hc, mul_assoc, sum_prod_pi fun b (u : (H × G) × Y → F) => ∏ v, T.stepPoly v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (incidentEdge2 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [ControlTemplate.matrixBlock, mul_sum]
  · simp only [bool_indicator_of_false hc, zero_mul]

def IsTransitive (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_orbit_constant_eq {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : IsTransitive fl)
    (i₀ : G) (f : H → Z → LaurentPoly) :
    ∑ θ : H × G → Z, ∏ v, (indicator2 (∀ p, θ (incidentEdge2 fl v p) = θ (incidentEdge2 fl v (false,
        i₀))) * f v (θ (incidentEdge2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra hNonzero
  have h1 : ∀ v p, θ (incidentEdge2 fl v p) = θ (v, i₀) := fun v =>
    of_indicator_ne_zero (left_ne_zero_of_mul fun h0 => hNonzero (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [incidentEdge2, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
