/- Reading edition
Proves monotonicity and strict monotonicity of chain dimension for subvarieties, bounds
the defect by a dimension difference, and upgrades uniform coordinate bounds to few
optimal subvarieties.
-/

import P.AdditionalResults.A.AtypicalCoverDefinitions
set_option autoImplicit false

namespace GrowthBounds.X
open Siegel2
variable {g : ℕ} {𝓕 : Set (CoordinateFamily g → ℂ)} {Γ : Subgroup (SubFamily g)}

theorem chain_lengths_bdd_above (h : FinitenessConditions 𝓕 Γ) (W : Set (CoordinateFamily g)) : BddAbove (chains2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem dim_mono2 (h : FinitenessConditions 𝓕 Γ) (W W' : Set (CoordinateFamily g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (chain_lengths_bdd_above h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem dim_lt_of_ssubset (h : FinitenessConditions 𝓕 Γ) (W W' : Set (CoordinateFamily g)) (hW : Subvariety2 𝓕 W) (hW' : Subvariety2 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ chains2 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (chain_lengths_bdd_above h W)
  refine le_csSup (chain_lengths_bdd_above h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem defect_le_dim_sub {W T : Set (CoordinateFamily g)} (hT : IsSpecialSet Γ T) (hWSubT : W ⊆ T) :
    sectionMassDefect 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold sectionMassDefect
  have h : sInf {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWSubT, rfl⟩
  omega

theorem exists_least_special_defect
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (hLeastExists2 : ∀ W, Subvariety2 𝓕 W → ∃ S, IsLeast {S | IsSpecialSet Γ S ∧ W ⊆ S} S) {W : Set (CoordinateFamily g)}
    (hW : Subvariety2 𝓕 W) :
    ∃ T, IsSpecialSet Γ T ∧ W ⊆ T ∧ (∀ T', IsSpecialSet Γ T' → W ⊆ T' → T ⊆ T') ∧
      sectionMassDefect 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, hWSubT⟩, hMinimal⟩ := hLeastExists2 W hW
  refine ⟨T, hT, hWSubT, fun T' h₁ h₂ => hMinimal ⟨h₁, h₂⟩, ?_⟩
  unfold sectionMassDefect
  have hNonempty : ({n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hWSubT, rfl⟩
  obtain ⟨S, hS, hWSub, hSn⟩ := Nat.sInf_mem hNonempty
  have h₁ : sInf {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWSubT, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (hMinimal ⟨hS, hWSub⟩)
  have h₃ : sInf {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem exists_optimal_atypical_superset (h : FinitenessConditions 𝓕 Γ) {S V : Set (CoordinateFamily g)} (hS : IsSpecialSet Γ S) (hVSubS : V ⊆ S) :
    ∀ W, Atypical2 𝓕 Γ S V W → ∃ Q, (Optimal2 𝓕 Γ V Q ∧ Atypical2 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := dim_mono2 h
  have hlt := dim_lt_of_ssubset h
  rintro W ⟨T, hT, -, hMax, hdim⟩
  have hW : Subvariety2 𝓕 W := hMax.prop.1
  have hWV : W ⊆ V := fun x hx => (hMax.prop.2 hx).1
  have hWSubT : W ⊆ T := fun x hx => (hMax.prop.2 hx).2
  have hLt : sectionMassDefect 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := defect_le_dim_sub (𝓕 := 𝓕) hT hWSubT
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety2 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    sectionMassDefect 𝓕 Γ W' ≤ sectionMassDefect 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have hDNonempty : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hBdd : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, hWVSub, -, rfl⟩
    exact hmono _ _ hWVSub⟩
  obtain ⟨U, hU, hWU, hUV, hUSpec, hdU⟩ := Nat.sSup_mem hDNonempty hBdd
  have hMaximal : Optimal2 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hUSub => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hUSub, hcon.trans hUSpec, rfl⟩
    have h₁ := le_csSup hBdd hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hLeastExists2, hDim⟩ := exists_least_special_defect hmono h.2.2.2 hU
  refine ⟨U, ⟨hMaximal, T', hT', hLeastExists2 S hS (hUV.trans hVSubS),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hYSpec⟩ hUY
    by_contra hYNotSubset
    have hss : U ⊂ Y := ⟨hUY, hYNotSubset⟩
    have h₁ := hMaximal.2.2 Y hY hss (hYSpec.trans Set.inter_subset_left)
    have h₂ := defect_le_dim_sub (𝓕 := 𝓕) hT'
      (hYSpec.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem few_optimal_of_coordinate_bounds {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) → FinitenessConditions (forms2 Γ) Γ) (h : UniformCoordinateBounds g M C κ) :
    AtypicalCoverBounds g M C κ := fun Γ hΓ S V hS hV hVSubS δ D e K he hK hc => by
  obtain ⟨f1, f2, hSplit⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | Optimal2 (forms2 Γ) Γ V Q ∧ Atypical2 (forms2 Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, hSplit Q a.1⟩,
    exists_optimal_atypical_superset (hs Γ hΓ) hS hVSubS⟩

theorem few_optimal_of_combined (hDataZ : ZilberPink2) (h : CombinedExplicitBoundsForm) : ExplicitAtypicalCover := fun g M h0 h1 =>
  few_optimal_of_coordinate_bounds (fun Γ hΓ => (hDataZ g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end GrowthBounds.X
