/- Reading edition
Bounds the change in flat value under finite setoid refinements using volume increments
and logarithmic quotient sizes, with a reverse bound under symmetry and separation
hypotheses.
-/

module

public import P.Auxiliary.W.WeightedTensorQuotientValuations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_out_of_le {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem copy_quotient_tensor_eq_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    copyColorToTag S q (fun _ a => Quotient.mk σ a.out) (fiberSumTensor w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [copyColorToTag, fiberSumTensor]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine ite_eq_of_iff ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotient_mk_out_of_le (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotient_mk_out_of_le (h o ho)]

omit [Fintype P] in
theorem g_eq_volume {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = imageHalfSupportIntegral y S := by
  have := hS.coe_sort
  rw [G.g_eq_half_support_integral, half_support_restrict_eq_volume]

private theorem refine_singleton_value_le {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    quotientValue G w y (refineOn κ {q} σ) ≤ quotientValue G w y κ + (imageHalfSupportIntegral y (insert q S) -
        imageHalfSupportIntegral y S) * logQuotientCard σ := by
  classical
  have tell := G.val_colorConstraint_le (fiberSumTensor w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v hVMem => by
      obtain ⟨x, hx⟩ := exists_preimage_of_fiber_sum_ne_zero hz
      rw [hx u, hx v, quotient_mk_out_of_le (h u hu), quotient_mk_out_of_le (h v hVMem)]) q
  rw [g_eq_volume G y hS, g_eq_volume G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.upper_companion (RatRestricts.sub' (fun p (a : Quotient (refineOn κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (copy_quotient_tensor_eq_sum w hS h q _).trans (sum_congr rfl fun x _ => ite_eq_of_iff (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ refineOn κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [refine_on_of_mem κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [refine_on_of_not_mem κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem refine_value_le {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    quotientValue G w y (refineOn κ N σ) ≤ quotientValue G w y κ + (imageHalfSupportIntegral y (N ∪ S) -
        imageHalfSupportIntegral y S) * logQuotientCard σ := by
  induction N using Finset.induction_on with
  | empty => simp [refine_on_empty]
  | insert q N _ ih =>
    have step := refine_singleton_value_le G w y (κ := refineOn κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [refineOn, hN]) fun hu => (refine_on_le ..).trans (h u hu)) q
    rw [refine_on_insert, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def IsInvariant2 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def IsTransitiveMod (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem invariant_top : IsInvariant2 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem IsInvariant2.inf2 {s s' : Setoid Ω} (h : IsInvariant2 Γ s) (h' : IsInvariant2 Γ s') : IsInvariant2 Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem IsInvariant2.refineOn (h : ∀ p, IsInvariant2 Γ (κ p)) (hσ : IsInvariant2 Γ σ) (N : Finset P) (p : P) :
    IsInvariant2 Γ (refineOn κ N σ p) := by
  unfold SupportQuotientGeometry.refineOn
  split_ifs
  exacts [(h p).inf2 hσ, h p]

omit [Fintype Ω] in
theorem IsTransitiveMod.mono {s s' : Setoid Ω} (h : IsTransitiveMod Γ s) (hs : s ≤ s') : IsTransitiveMod Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def IsInvariant2.quotientAction {s : Setoid Ω} (h : IsInvariant2 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def IsInvariant2.perm_matrix {s : Setoid Ω} (h : IsInvariant2 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.quotientAction
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem IsInvariant2.perm_apply_mk {s : Setoid Ω} (h : IsInvariant2 Γ s) (g : Γ) (x : Ω) :
    h.perm_matrix g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem le_refine_singleton_value (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, IsInvariant2 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : IsInvariant2 Γ σ) (hσ' : IsTransitiveMod Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    quotientValue G w y κ + (imageHalfSupportIntegral y (insert q S) - imageHalfSupportIntegral y S) *
        logQuotientCard σ ≤ quotientValue G w y (refineOn κ {q} σ) := by
  classical
  let := hσ.quotientAction
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := equivariant_coordinate_value_gain G (I := Quotient σ) (fun p => (hκ p).perm_matrix)
      (fiberSumTensor w fun p => Quotient.mk (κ p))
    (fiber_sum_ne_zero_of_injective h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [half_support_restrict_eq_volume, half_support_restrict_eq_volume, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.upper_companion (rat_restricts_of_fiber_relations w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (refine_on_le κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : refineOn κ {q} σ p ≤ σ := by simp [refineOn, hp]
      exact hle hx'
    · rw [copy_quotient_tensor_eq_sum w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => ite_eq_of_iff Iff.rfl
  · rw [fiberSumTensor, fiberSumTensor, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact ite_eq_of_iff (forall_congr' fun p => by rw [← (hκ p).perm_apply_mk, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).perm_apply_mk, quotient_mk_out_of_le h, quotient_mk_out_of_le h]
    rfl

theorem le_refine_value (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, IsInvariant2 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : IsInvariant2 Γ σ) (hσ' : IsTransitiveMod Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    quotientValue G w y κ + (imageHalfSupportIntegral y (N ∪ S) - imageHalfSupportIntegral y S) * logQuotientCard σ ≤
        quotientValue G w y (refineOn κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [refine_on_empty]
  | insert q N _ ih =>
    have step := le_refine_singleton_value G y (κ := refineOn κ N σ) hw h0 (IsInvariant2.refineOn hκ hσ N)
      (fun x x' hx => hsep x x' fun p => refine_on_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [refineOn, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((refine_on_le ..).trans h) q
    rw [refine_on_insert, insert_union]
    linarith

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
