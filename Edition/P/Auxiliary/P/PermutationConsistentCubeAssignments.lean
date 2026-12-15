/- Reading edition
Constructs permutations cycling within fibers and proves that consistent local assignments
correspond uniquely to auxiliary cube values, preserving weighted sums and products of
shifted factors.
-/

module

public import P.Auxiliary.L.LatticeRelationFunctionFamilies
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma exists_perm_invariant_implies_const (α : Type) [Fintype α] : ∃ c : Equiv.Perm α, ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma exists_fiberwise_cyclic_perm {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => exists_perm_invariant_implies_const {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q

abbrev boxTensor (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace boxTensor
variable {C A Pl U : Type} {T T' l : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A → BinaryVector T × (Pl ⊕ U))

def variableLabel : boxTensor C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def agreeOff : boxTensor C A Pl U → BinaryVector T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def liftArgumentPerm (ρ : Equiv.Perm A) : Equiv.Perm (boxTensor C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def intStep : boxTensor C A Pl U × BinaryVector T' → Option A → Option (Option (Pl × BinaryVector T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma exists_unique_input_slot (o : Pl × BinaryVector T') :
    ∃! p : (boxTensor C A Pl U × BinaryVector T') × Option A, intStep p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [intStep]
  rintro rfl
  simp

variable (x : Pl × BinaryVector T' → LatticeExpression l)
def dyadicScale (u : BinaryVector T → U → F) : Option (Pl ⊕ U) → BinaryVector T' → LatticeExpression l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def shiftedVariableValue (u : BinaryVector T → U → F) (p : boxTensor C A Pl U) (g : BinaryVector T') :
    LatticeExpression l := dyadicScale ε x u (variableLabel arg p) (g + agreeOff ε arg p)
def packInputs (u : BinaryVector T → U → F) : boxTensor C A Pl U × BinaryVector T' → Option A → LatticeExpression l
  | (p, g), none => shiftedVariableValue ε arg x u p g
  | (.inl c, g), some r => shiftedVariableValue ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure Deduction2 (σ : Equiv.Perm (boxTensor C A Pl U)) (ρ : Equiv.Perm A) (a : boxTensor C A Pl U × BinaryVector T' →
    Option A → LatticeExpression l) :
    Prop where
  sat : ∀ v i, IsSaturated2 x (intStep v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (agreeOff ε arg p - agreeOff ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (liftArgumentPerm ρ p, g) (some r)

variable {σ : Equiv.Perm (boxTensor C A Pl U)} {ρ : Equiv.Perm A}
lemma canonical_assignment_injective : (packInputs ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [packInputs, shiftedVariableValue, dyadicScale, variableLabel, agreeOff] using congrFun₃ e (.inr (some (.inr j)),
      (ε.symm G).1) none (ε.symm G).2

lemma canonical_assignment_consistent (s1 : ∀ p, variableLabel arg (σ p) = variableLabel arg p) (u : BinaryVector T →
    U → F) : Deduction2 ε arg x σ ρ (packInputs ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [intStep, IsSaturated2, packInputs, shiftedVariableValue,
      dyadicScale, variableLabel, agreeOff]
  own c t g := rfl
  var p g := by simp only [packInputs, shiftedVariableValue, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl

variable {ε arg x} in
lemma Deduction2.eq_canonical_assignment {a} (h : Deduction2 ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : boxTensor C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, variableLabel arg q = variableLabel arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = packInputs ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu : (fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k : ∀ p g, a (p, g) none = boxTensor.shiftedVariableValue ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g + agreeOff ε arg p - agreeOff ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (variableLabel arg p)) rfl
    simp only [add_sub_cancel_right, show agreeOff ε arg (.inr (variableLabel arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (variableLabel arg p), g + agreeOff ε arg p) none
    rw [e1, boxTensor.shiftedVariableValue]
    generalize variableLabel arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [dyadicScale, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_identify_eq (s1 : ∀ p, variableLabel arg (σ p) = variableLabel arg p)
    (s2 : ∀ (β : Type) (w : boxTensor C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, variableLabel arg q = variableLabel arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (boxTensor C A Pl U × BinaryVector T' → Option A → LatticeExpression l) → LaurentPoly) :
    ∑ u, Φ (packInputs ε arg x u) = ∑ a, indicator2 (Deduction2 ε arg x σ ρ a) * Φ a :=
  Fintype.sum_of_injective _ (canonical_assignment_injective ε arg x) _ _
    (fun a ha => by rw [bool_indicator_of_false fun h => ha ⟨_, (h.eq_canonical_assignment s2 r2).symm⟩, zero_mul])
    fun u => by rw [bool_indicator_of_true (canonical_assignment_consistent ε arg x s1 u), one_mul]

lemma prod_shifted_factors_eq (φ : C → (A → F) → LaurentPoly) (t₀ : A) (u : BinaryVector T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => packInputs ε arg x u (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have : ε (g + (ε.symm (arg c r).1).1, q + (ε.symm (arg c r).1).2) = ε (g, q) + (arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e : (arg c r).2 with o | o <;> simp [packInputs, shiftedVariableValue, dyadicScale, variableLabel, agreeOff, e, this]

end boxTensor
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
