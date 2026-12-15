/- Reading edition
Unfolds the inductive center condition into its four cases, gives the converse and an iff,
a constructor using an empty-support factor, and monotonicity of both center conditions in
the allowed set.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.InductiveCenterConditions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

theorem center_condition_cases {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ orderLocus N μ) ∧ AuxiliaryCenterCondition W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          CenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | basic2 h => exact Or.inl h
  | exists_cubic_dominant hm => exact Or.inr (Or.inl hm)
  | decompose2 M N μ hI hM hMultLe3 hDataZ hStageHyp2 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, hMultLe3, hDataZ, hStageHyp2⟩))
  | localize U hU hStageHyp2 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, hStageHyp2⟩))

theorem center_condition_of_cases {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ orderLocus N μ) ∧ AuxiliaryCenterCondition W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          CenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    CenterCondition W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, hMultLe3, hDataZ, hStageHyp2⟩ | ⟨U, hU, hStageHyp2⟩
  · exact CenterCondition.basic2 h
  · exact CenterCondition.exists_cubic_dominant h
  · exact CenterCondition.decompose2 M N μ hI hM hMultLe3 hDataZ hStageHyp2
  · exact CenterCondition.localize U hU hStageHyp2

theorem center_condition_iff {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    CenterCondition W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ orderLocus N μ) ∧ AuxiliaryCenterCondition W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            CenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨center_condition_cases, center_condition_of_cases⟩

theorem center_condition_of_empty_factor {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (hMultLe3 : m ≤ μ)
    (hDataZ : (Z.support : Set ↥W) ⊆ orderLocus N μ)
    (hStageHyp2 : AuxiliaryCenterCondition W p N μ Mem Z) :
    CenterCondition W p I m Mem Z := by
  refine CenterCondition.decompose2 M N μ hI ?_ hMultLe3 hDataZ hStageHyp2
  rw [hM]
  exact Set.empty_subset Mem

private theorem center_condition_mono_aux {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) :
    ∀ memSet : Set ↥W, Mem ⊆ memSet → CenterCondition W p I m memSet Z := by
  refine CenterCondition.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ memSet : Set ↥W, Mem ⊆ memSet → CenterCondition W p I m memSet Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ memSet : Set ↥W, Mem ⊆ memSet → AuxiliaryCenterCondition W p N μ memSet Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem memSet hsub
    exact CenterCondition.basic2 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm memSet _
    exact CenterCondition.exists_cubic_dominant hm
  · intro W p I m Mem Z M N μ hI hM hMultLe3 hDataZ _ ih memSet hsub
    exact CenterCondition.decompose2 M N μ hI (Set.Subset.trans hM hsub) hMultLe3 hDataZ (ih memSet hsub)
  · intro W p I m Mem Z U hU _ ih memSet hsub
    refine CenterCondition.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' memSet) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem memSet hsub
    exact AuxiliaryCenterCondition.basic2 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z hMultLe3 memSet _
    exact AuxiliaryCenterCondition.exists_cubic_dominant hMultLe3
  · intro W p N μ Mem Z U hU _ ih memSet hsub
    refine AuxiliaryCenterCondition.ofLocal U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' memSet) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal _ ih memSet hsub
    refine AuxiliaryCenterCondition.exists_factor_of_surjective U hU H hH hSupportSub4 hSubset56 J hNone hSome ?_ ?_
    · intro z hz localIdeal hComapEq7 x hx
      exact hJLocal z hz localIdeal hComapEq7 x fun hmem => hx (hsub hmem)
    · intro z hz localIdeal hComapEq7
      exact ih z hz localIdeal hComapEq7 (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' memSet)
        (Set.preimage_mono hsub)

theorem center_condition_mono {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem memSet : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ memSet)
    (h : CenterCondition W p I m Mem Z) :
    CenterCondition W p I m memSet Z := by
  exact center_condition_mono_aux h memSet hsub

private theorem aux_center_condition_mono_aux {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    ∀ memSet : Set ↥W, Mem ⊆ memSet → AuxiliaryCenterCondition W p N μ memSet Z := by
  refine @AuxiliaryCenterCondition.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ memSet : Set ↥W, Mem ⊆ memSet → CenterCondition W p I m memSet Z)
    (fun W p N μ Mem Z _ => ∀ memSet : Set ↥W, Mem ⊆ memSet → AuxiliaryCenterCondition W p N μ memSet Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem memSet hs
    exact CenterCondition.basic2 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm memSet _
    exact CenterCondition.exists_cubic_dominant hm
  · intro W p I m Mem Z M N μ hI hM hMultLe3 hDataZ _ ih memSet hs
    exact CenterCondition.decompose2 M N μ hI (Set.Subset.trans hM hs) hMultLe3 hDataZ (ih memSet hs)
  · intro W p I m Mem Z U hU _ ih memSet hs
    exact CenterCondition.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' memSet) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem memSet hs
    exact AuxiliaryCenterCondition.basic2 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z hMultLe3 memSet _
    exact AuxiliaryCenterCondition.exists_cubic_dominant hMultLe3
  · intro W p N μ Mem Z U hU _ ih memSet hs
    exact AuxiliaryCenterCondition.ofLocal U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' memSet) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal _ ih memSet hs
    refine AuxiliaryCenterCondition.exists_factor_of_surjective U hU H hH hSupportSub4 hSubset56 J hNone hSome ?_ ?_
    · intro z hz localIdeal hIndexJ x hx
      exact hJLocal z hz localIdeal hIndexJ x fun hm => hx (hs hm)
    · intro z hz localIdeal hIndexJ
      exact ih z hz localIdeal hIndexJ (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' memSet)
        (Set.preimage_mono hs)

theorem aux_center_condition_mono {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem memSet : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ memSet)
    (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W p N μ memSet Z := by
  exact aux_center_condition_mono_aux h memSet hsub

end SchemeGeometry
