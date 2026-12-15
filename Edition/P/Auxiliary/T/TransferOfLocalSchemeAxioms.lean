/- Reading edition
Transfers uniform comparisons under scheme sums to quotient classes and derives
additivity, domination, and local prime axioms for the induced scheme functional under the
stated hypotheses.
-/

module

public import P.Auxiliary.S.SchemeClassesUnderReindexing
public import P.Auxiliary.T.TranslationBoundsAndGroupCompletion
public import P.Auxiliary.L.LocalPartitionPathClosure

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : Functional BinaryIndex} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : Scheme2 BinaryIndex ρ κ}
  {s' : Scheme2 BinaryIndex ρ' κ'}

theorem translation_bound_of_sum_le (hq : IsSchemeMonotone I E q) (hs : s.IsStandard (Local2 I E)) (hs' :
    s'.IsStandard (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Scheme2 BinaryIndex ρ₁ κ₁), t.IsStandard (Local2 I E) →
      q (s.sum2 t) ≤ q (s'.sum2 t) + c) : IsTranslationBound (classFunctional q) (weightLevelSet hs) (weightLevelSet hs') c := fun u =>
  u.indicator2 fun ht => by
    rw [class_add_class, class_add_class, class_functional_mk hq, class_functional_mk hq]
    exact h _ ht

theorem exists_nat_cutoff_of_le_atTop (hs : s.IsStandard (Local2 I E)) : ∃ (x : ρ → PartitionPath BinaryIndex) (β : ρ →
    ℝ) (hx : ∀ j, Local2 I E (x j)),
    ∀ q : Functional BinaryIndex, IsSchemeMonotone I E q → IsTranslationBound (classFunctional q)
        (weightLevelSet (is_standard_diagonal hx β)) (weightLevelSet hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => translation_bound_of_sum_le hq _ _ fun t ht => ?_⟩
  have h : PreservesSchemeData (Scheme2.diagonal2 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact PreservesSchemeData.le hq (is_standard_sum4 (is_standard_diagonal (fun j => hs.1 _) _) ht) (is_standard_sum4 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.sum2 (PreservesSchemeData.refl2 t))

theorem rel_mono_antitone (hq : IsSchemeMonotone I E q) (hs : s.IsStandard (Local2 I E)) (hs' :
    s'.IsStandard (Local2 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (hWitness : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : IsTranslationBound (classFunctional q)
        (weightLevelSet hs') (weightLevelSet hs) 0 := by
  classical
  refine translation_bound_of_sum_le hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.sum2 t) (s'.sum2 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (is_standard_sum4 hs ht) (is_standard_sum4 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [Scheme2.sum2, Scheme2.glue2, Matrix.fromBlocks_multiply, hWitness]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra hNonzero
        exact hi (Matrix.one_apply_ne hNonzero)
      exact ⟨rfl, le_rfl⟩

theorem translation_bound_sum_glue (hq : IsSchemeMonotone I E q) (hCompat22 : IsGlueMonotone I E q) (hs :
    s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.glue2 u s').IsStandard (Local2 I E)) :
    IsTranslationBound (classFunctional q) (weightLevelSet (is_standard_sum4 hs hs')) (weightLevelSet hu) 0 := by
  refine translation_bound_of_sum_le hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : PreservesSchemeData ((s.glue2 u s').sum2 t) (s.glue2 (Matrix.fromCols u 0) (s'.sum2 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have hWitness : (s.glue2 (Matrix.fromCols u 0) (s'.sum2 t)).IsStandard (Local2 I E) := by
    refine ⟨(is_standard_sum4 hs (is_standard_sum4 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (is_standard_sum4 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (sum_assoc_equiv s s' t).eq hq (is_standard_sum4 (is_standard_sum4 hs hs') ht)
      (is_standard_sum4 hs (is_standard_sum4 hs' ht)),
    IsSchemeEquiv.eq hq (is_standard_sum4 hu ht) hWitness ⟨_, _, hiso⟩]
  exact hCompat22 _ _ _ hs (is_standard_sum4 hs' ht) hWitness

theorem scale_column_sum_eq [DecidableEq κ] (hprime : IsColumnScaleInvariant I E q ℓ) (hs : s.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {i : κ} (hi : (s.scaleColumn i ℓ 1).IsStandard (Local2 I E)) :
    q ((s.scaleColumn i ℓ 1).sum2 s') = q (s.sum2 s') := by
  classical
  have e : (s.scaleColumn i ℓ 1).sum2 s' = (s.sum2 s').scaleColumn (.inl i) ℓ 1 := by
    simp only [Scheme2.sum2, Scheme2.glue2, Scheme2.scaleColumn]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (is_standard_sum4 hs hs') (e ▸ is_standard_sum4 hi hs')

end rel

variable {Δ : SchemeClass I E →+ ℝ} (hΔ : ∀ a b c, IsTranslationBound (classFunctional q) a b c → Δ a ≤ Δ b + c)

theorem scheme_functional_sum_additive (Δ : SchemeClass I E →+ ℝ) : IsSumAdditive I E (schemeFunctional Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [scheme_functional_apply _ (is_standard_sum4 hs hs'), scheme_functional_apply _ hs, scheme_functional_apply _ hs',
      ← class_add_class, map_add]

include hΔ

theorem scheme_functional_eq_of_sum_eq (hq : IsSchemeMonotone I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : Scheme2 BinaryIndex ρ κ}
    (h₁ : s₁.IsStandard (Local2 I E)) (h₂ : s₂.IsStandard (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Scheme2 BinaryIndex ρ₁ κ₁), t.IsStandard (Local2 I E) →
      q (s₁.sum2 t) = q (s₂.sum2 t) + c) : schemeFunctional Δ s₁ = schemeFunctional Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (translation_bound_of_sum_le hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (translation_bound_of_sum_le hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [scheme_functional_apply _ h₁, scheme_functional_apply _ h₂]
  linarith

theorem scheme_functional_sum_eq_of_sum_eq (hq : IsSchemeMonotone I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : Scheme2 BinaryIndex ρ κ} {s' : Scheme2 BinaryIndex ρ' κ'} (h₁ : s₁.IsStandard (Local2 I E))
        (h₂ : s₂.IsStandard (Local2 I E))
    (hs' : s'.IsStandard (Local2 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : Scheme2 BinaryIndex ρ₁ κ₁), t.IsStandard (Local2 I E) →
      q (s₁.sum2 t) = q (s₂.sum2 t) + c) : schemeFunctional Δ (s₁.sum2 s') = schemeFunctional Δ (s₂.sum2 s') + c := by
  have e₁ : schemeFunctional Δ (s₁.sum2 s') = schemeFunctional Δ s₁ + schemeFunctional Δ s' := scheme_functional_sum_additive Δ _ _ h₁ hs'
  have e₂ : schemeFunctional Δ (s₂.sum2 s') = schemeFunctional Δ s₂ + schemeFunctional Δ s' := scheme_functional_sum_additive Δ _ _ h₂ hs'
  rw [e₁, e₂, scheme_functional_eq_of_sum_eq hΔ hq h₁ h₂ h, add_right_comm]

theorem scheme_functional_le_of_subadditive (hq : IsSchemeMonotone I E q) (hsub : IsSumSubadditive I E q)
    [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) : schemeFunctional Δ s ≤ q s := by
  have h : IsTranslationBound (classFunctional q) (weightLevelSet hs) 0 (q s) := fun u => u.indicator2 fun ht => by
    rw [zero_add, class_add_class, class_functional_mk hq, class_functional_mk hq, add_comm]
    exact hsub _ _ hs ht
  rw [scheme_functional_apply _ hs]
  simpa using hΔ _ _ _ h

theorem scheme_functional_local_prime_axioms (hq : LocalPrimeAxioms I E q J ℓ) (hsub : IsSumSubadditive I E q) :
    LocalPrimeAxioms I E (schemeFunctional Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ hWitness hm := by
    beta_reduce
    rw [scheme_functional_apply _ hs, scheme_functional_apply _ hs']
    simpa using hΔ _ _ _ (rel_mono_antitone hq.mono hs hs' h₁ h₂ hWitness hm)
  degree_blockSum_ge s u s' hs hs' hu := by
    beta_reduce
    rw [scheme_functional_apply _ (is_standard_sum4 hs hs'), scheme_functional_apply _ hu]
    simpa using hΔ _ _ _ (translation_bound_sum_glue hq.mono hq.degree_blockSum_ge hs hs' hu)
  prime s i hs hi := by
    simpa using scheme_functional_eq_of_sum_eq hΔ hq.mono hi hs (c :=
        0) fun t ht => by rw [scale_column_sum_eq hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have hWitness : (s.mapPaths (PartitionPath.move g)).IsStandard (Local2 I E) := ⟨fun i => local_move (hs.1 i) hg, hs.2⟩
    simpa using scheme_functional_sum_eq_of_sum_eq hΔ hq.mono hWitness hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have hWitness : (s.mapPaths fun x => x.add x').IsStandard (Local2 I E) := ⟨fun i => local_add (hs.1 i) hx, hs.2⟩
    simpa using scheme_functional_sum_eq_of_sum_eq hΔ hq.mono hWitness hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    scheme_functional_sum_eq_of_sum_eq hΔ hq.mono (s₁ := s.withShifts fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (scheme_functional_le_of_subadditive hΔ hq.mono hsub hs).trans (hq.le s hs)

end AuxiliaryTheory.PlanarValuation.SchemeFunctionalExtension
