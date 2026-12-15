/- Reading edition
Splits transports and subgradients across scheme sums, computes diagonal transport
entropy, and packages admissible entropy bounds into an additive submonoid of scheme
classes paired with reals.
-/

module

public import P.Auxiliary.S.SchemeClassesUnderReindexing

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {J : Functional BinaryIndex} {W : ℝ}

def ImportedBelow [Fintype ρ] [Fintype κ] (J : Functional BinaryIndex) (W : ℝ) (s : Scheme2 BinaryIndex ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsSubgradient J s sh → IsTransport s.v sh w → r + transportEntropy s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : Scheme2 BinaryIndex ρ κ} {s' :
    Scheme2 BinaryIndex ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem transport_left_block (h : IsTransport (s.sum2 s').v sh w) : IsTransport s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i hWitness := h.supp (.inl j) (.inl i) hWitness
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem transport_right_block (h : IsTransport (s.sum2 s').v sh w) : IsTransport s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i hWitness := h.supp (.inr j) (.inr i) hWitness
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem transport_entropy_sum (h : IsTransport (s.sum2 s').v sh w) :
    transportEntropy (s.sum2 s').v w = transportEntropy s.v w.toBlocks₁₁ + transportEntropy s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [transportEntropy, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (hAddRelation : IsSumAdditive I E J) (hs : s.IsStandard (Local2 I E))
  (hs' : s'.IsStandard (Local2 I E))
include hAddRelation hs hs'

theorem subgradient_sum_left (h : IsSubgradient J (s.sum2 s') sh) : IsSubgradient J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.sum2 s').withShifts (Sum.elim β s'.β)) = J (s.withShifts β) + J s' := hAddRelation (s.withShifts β) s' hs hs'
  have h₃ : J (s.sum2 s') = J s + J s' := hAddRelation s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [Scheme2.sum2, Scheme2.glue2, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem subgradient_sum_right (h : IsSubgradient J (s.sum2 s') sh) : IsSubgradient J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.sum2 s').withShifts (Sum.elim s.β β)) = J s + J (s'.withShifts β) := hAddRelation s (s'.withShifts β) hs hs'
  have h₃ : J (s.sum2 s') = J s + J s' := hAddRelation s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [Scheme2.sum2, Scheme2.glue2, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem ImportedBelow.sum2 {r r' : ℝ} (h : ImportedBelow J W s r) (h' : ImportedBelow J W s' r') :
    ImportedBelow J W (s.sum2 s') (r + r') := by
  intro sh w hShift14 hw
  have h₁ := h _ _ (subgradient_sum_left hAddRelation hs hs' hShift14) (transport_left_block hw)
  have h₂ := h' _ _ (subgradient_sum_right hAddRelation hs hs' hShift14) (transport_right_block hw)
  rw [transport_entropy_sum hw, hAddRelation s s' hs hs']
  linarith

end sum

theorem transport_entropy_identity [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : IsTransport (1 : Matrix ρ ρ ℤ) sh w) : transportEntropy (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i hNonzero => h.supp j i (Matrix.one_apply_ne hNonzero.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ hNonzero => off i i' hNonzero) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem imported_below_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : IsDiagonalNormalized I E J) {x : ρ → PartitionPath BinaryIndex}
    (hx : ∀ j, Local2 I E (x j)) (β : ρ → ℝ) : ImportedBelow J W (Scheme2.diagonal2 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : transportEntropy (Scheme2.diagonal2 x β).v w = 0 := transport_entropy_identity hw
  rw [this, hdiag x β hx, add_zero]

theorem defect_entropy_bound_iff_imported {P : Finset ℕ} {Δ : ℕ → Functional BinaryIndex} : HasDefectEntropyBound I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 BinaryIndex ρ κ), s.IsStandard (Local2 I E) →
      ∀ r, ImportedBelow J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hShift14, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w hShift14 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hNonzero
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w hShift14 hw => by
      have hlt := not_le.1 fun hle => hNonzero ⟨sh, w, hShift14, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def entropyBoundSubmonoid (hAddRelation : IsSumAdditive I E J) (hdiag : IsDiagonalNormalized I E J) (W : ℝ) :
    AddSubmonoid (SchemeClass I E × ℝ) where
  carrier := {x | ∃ a : FiniteLocalScheme I E, x.1 = weightLevelSet a.valid ∧ ImportedBelow J W a.s x.2}
  zero_mem' := ⟨⟨empty_scheme_standard⟩, rfl, by
    simpa [empty2] using imported_below_diagonal (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨is_standard_sum4 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, class_add_class], h.sum2 hAddRelation a.valid b.valid h'⟩

end AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension
