/- Reading edition
Uses chains of irreducible closed sets to prove strict dimension drop for nonempty closed
subsets containing no irreducible component of a finite-dimensional space.
-/

import Mathlib
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u v

open TopologicalSpace AlgebraicGeometry

namespace SchemeGeometry

open Order in
private theorem krull_dim_eq_iSup_chain_length {Z : Type*} [TopologicalSpace Z] :
    topologicalKrullDim Z =
      ⨆ p : LTSeries (IrreducibleCloseds Z), (p.length : WithBot ℕ∞) := rfl

private def liftIrreducibleClosed {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) : IrreducibleCloseds X :=
  ⟨Subtype.val '' a.1, a.2.image _ continuous_subtype_val.continuousOn,
    hY.isClosedMap_subtype_val _ a.3⟩

private theorem coe_lift_irreducible_closed {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((liftIrreducibleClosed hY a : IrreducibleCloseds X) : Set X) = Subtype.val '' (a : Set ↥Y) := rfl

private theorem lift_irreducible_closed_subset {X : Type u} [TopologicalSpace X] {Y : Set X} (hY : IsClosed Y)
    (a : IrreducibleCloseds ↥Y) :
    ((liftIrreducibleClosed hY a : IrreducibleCloseds X) : Set X) ⊆ Y := by
  rw [coe_lift_irreducible_closed]
  rintro x ⟨y, -, rfl⟩
  exact y.2

private theorem strict_mono_lift_irreducible_closed {X : Type u} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : StrictMono (liftIrreducibleClosed hY) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, coe_lift_irreducible_closed, coe_lift_irreducible_closed]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : Subtype.val '' (a : Set ↥Y) = Subtype.val '' (b : Set ↥Y) := by
      rw [← coe_lift_irreducible_closed hY a, ← coe_lift_irreducible_closed hY b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h1))

private theorem exists_component_containing2 {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsIrreducible s) :
    ∃ C : Set X, C ∈ irreducibleComponents X ∧ IsIrreducible C ∧ IsClosed C ∧ s ⊆ C := by
  obtain ⟨t, ht, hst, hmax⟩ := exists_preirreducible s hs.2
  have htIrreducible : IsIrreducible t := ⟨hs.1.mono hst, ht⟩
  have htc : closure t = t := hmax (closure t) ht.closure subset_closure
  exact ⟨t, ⟨htIrreducible, fun u hu htu => le_of_eq (hmax u hu.2 htu)⟩, htIrreducible,
    closure_eq_iff_isClosed.mp htc, hst⟩

private theorem irreducible_closeds_nonempty_of_point {Z : Type u} [TopologicalSpace Z] (z : Z) :
    Nonempty (IrreducibleCloseds Z) :=
  ⟨⟨closure {z}, ⟨⟨z, subset_closure rfl⟩, isPreirreducible_singleton.closure⟩,
    isClosed_closure⟩⟩

open Order in
theorem krull_dim_lt_of_closed_no_component
    {X : Type u} [TopologicalSpace X] (Y : Set X) (hY : IsClosed Y) (hNonzero : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim X < ⊤) :
    topologicalKrullDim ↥Y < topologicalKrullDim X := by
  have key : ∀ p : LTSeries (IrreducibleCloseds ↥Y),
      (((p.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    intro p
    obtain ⟨q, hqLength, hqLast⟩ :
        ∃ q : LTSeries (IrreducibleCloseds X),
          q.length = p.length ∧ q.last = liftIrreducibleClosed hY p.last :=
      ⟨p.map (liftIrreducibleClosed hY) (strict_mono_lift_irreducible_closed hY), rfl, rfl⟩
    obtain ⟨C, hCompMem, hCIrreducible, hClosedC, hsub⟩ := exists_component_containing2 q.last.2
    have hSubset4 : ((q.last : IrreducibleCloseds X) : Set X)
        ⊆ ((⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) : Set X) := hsub
    have hlt : q.last < (⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) := by
      refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp hSubset4) ?_
      intro h
      refine hcomp C hCompMem ?_
      have hc : ((⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) : Set X) ⊆ Y := by
        rw [← h, hqLast]
        exact lift_irreducible_closed_subset hY p.last
      exact hc
    have hs1 : (q.snoc (⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) hlt).length = q.length + 1 := rfl
    have hSqrtLe4 : (q.snoc (⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) hlt).length = p.length + 1 := by
      omega
    have h1 : ((q.snoc (⟨C, hCIrreducible, hClosedC⟩ : IrreducibleCloseds X) hlt).length : WithBot ℕ∞)
        ≤ ⨆ r : LTSeries (IrreducibleCloseds X), (r.length : WithBot ℕ∞) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds X) => (r.length : WithBot ℕ∞)) _
    rw [hSqrtLe4] at h1
    rw [krull_dim_eq_iSup_chain_length, WithBot.coe_natCast]
    exact h1
  obtain ⟨hyPos, hy0⟩ := hNonzero
  obtain ⟨a0⟩ := irreducible_closeds_nonempty_of_point (⟨hyPos, hy0⟩ : ↥Y)
  have hp0 : (((1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    key ⟨0, fun _ => a0, fun i => i.elim0⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := by
    intro hb
    rw [hb] at hp0
    exact WithBot.coe_ne_bot (le_bot_iff.mp hp0)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have heNeTop : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp heNeTop
  have hD : topologicalKrullDim X = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← he, ← hN]
  rw [hD] at hp0
  have hN1 : 1 ≤ N := by
    have h2 := WithBot.coe_le_coe.mp hp0
    exact_mod_cast h2
  have hbound : (⨆ p : LTSeries (IrreducibleCloseds ↥Y), (p.length : WithBot ℕ∞))
      ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞) := by
    refine iSup_le fun p => ?_
    show ((p.length : ℕ) : WithBot ℕ∞) ≤ ((((N - 1 : ℕ)) : ℕ∞) : WithBot ℕ∞)
    have hk := key p
    rw [hD] at hk
    have h3 : p.length + 1 ≤ N := by
      have h2 := WithBot.coe_le_coe.mp hk
      exact_mod_cast h2
    have h4 : p.length ≤ N - 1 := by omega
    rw [← WithBot.coe_natCast]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)
  have h5 : N - 1 < N := by omega
  have h6 : (((N - 1 : ℕ)) : ℕ∞) < ((N : ℕ) : ℕ∞) := by exact_mod_cast h5
  rw [krull_dim_eq_iSup_chain_length (Z := ↥Y), hD]
  exact lt_of_le_of_lt hbound (WithBot.coe_lt_coe.mpr h6)

private def mapIrreducibleClosed {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) : IrreducibleCloseds Y :=
  ⟨e '' a.1, a.2.image e e.continuous.continuousOn, e.isClosedMap _ a.3⟩

private theorem coe_map_irreducible_closed {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (a : IrreducibleCloseds X) :
    ((mapIrreducibleClosed e a : IrreducibleCloseds Y) : Set Y) = e '' (a : Set X) := rfl

private theorem strict_mono_map_irreducible_closed {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : StrictMono (mapIrreducibleClosed e) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, coe_map_irreducible_closed, coe_map_irreducible_closed]
    exact Set.image_mono (SetLike.coe_subset_coe.mpr hab.le)
  · intro h
    have h1 : e '' (a : Set X) = e '' (b : Set X) := by
      rw [← coe_map_irreducible_closed e a, ← coe_map_irreducible_closed e b, h]
    exact hab.ne (SetLike.coe_injective (Set.image_injective.mpr e.injective h1))

open Order in
private theorem krull_dim_le_of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [krull_dim_eq_iSup_chain_length (Z := X), krull_dim_eq_iSup_chain_length (Z := Y)]
  refine iSup_le fun p => ?_
  have h := le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞))
    (p.map (mapIrreducibleClosed e) (strict_mono_map_irreducible_closed e))
  exact h

theorem krull_dim_eq_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (krull_dim_le_of_homeomorph e) (krull_dim_le_of_homeomorph e.symm)

private theorem krull_dim_to_nat_lt_of_finite {a b : WithBot ℕ∞} (h : a < b) (hb : b < ⊤) :
    krullDimToNat a < krullDimToNat b := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe n =>
    have hn : n ≠ ⊤ := by
      rintro rfl
      exact lt_irrefl _ hb
    induction a using WithBot.recBotCoe with
    | bot =>
      rw [krullDimToNat_bot, krullDimToNat_coe]
      omega
    | coe m =>
      have hmn : m < n := WithBot.coe_lt_coe.mp h
      have hm : m ≠ ⊤ := ne_top_of_lt hmn
      obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hm
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hn
      subst hM
      subst hN
      rw [krullDimToNat_coe, krullDimToNat_coe]
      have hMN : M < N := by exact_mod_cast hmn
      have e1 : ((M : ℕ∞)).toNat = M := by simp
      have e2 : ((N : ℕ∞)).toNat = N := by simp
      omega

theorem scheme_dim_nat_lt_of_krull_dim_lt (Z X : Scheme.{u})
    (h : topologicalKrullDim ↥Z < topologicalKrullDim ↥X)
    (hfin : topologicalKrullDim ↥X < ⊤) :
    schemeDimNat Z < schemeDimNat X := krull_dim_to_nat_lt_of_finite h hfin

theorem scheme_dim_lt_of_closed_no_component (X Z : Scheme.{u}) (Y : Set ↥X)
    (hY : IsClosed Y) (hNonzero : Y.Nonempty)
    (hcomp : ∀ C ∈ irreducibleComponents ↥X, ¬ C ⊆ Y)
    (hfin : topologicalKrullDim ↥X < ⊤)
    (e : ↥Z ≃ₜ ↥Y) :
    schemeDimNat Z < schemeDimNat X := by
  have h := krull_dim_lt_of_closed_no_component Y hY hNonzero hcomp
    hfin
  refine scheme_dim_nat_lt_of_krull_dim_lt Z X ?_ hfin
  rw [krull_dim_eq_of_homeomorph e]
  exact h

end SchemeGeometry
