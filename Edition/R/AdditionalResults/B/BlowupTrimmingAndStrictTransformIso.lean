/- Reading edition
Shows that matching unit centers determine identical trimming indices and lengths, and
computes strict transforms for unit centers and precomposition by isomorphisms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BlowupSequence2

variable {X Y : Scheme.{u}}

private theorem nextNonunitOrEnd_le_of_top_iff (s : BlowupSequence2 X) (t : BlowupSequence2 Y)
    (hlen : s.length = t.length)
    (hTopIff : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.nextNonunitOrEnd a ≤ t.nextNonunitOrEnd a := by
  refine s.next_nonunit_or_end_min (t.le_next_nonunit_or_end a) ?_
  rcases Nat.lt_or_ge (t.nextNonunitOrEnd a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.nextNonunitOrEnd a < t.length := by rw [← hlen]; exact h
    rcases t.next_center_ne_top_or_end a with hd | hd
    · intro hc
      exact hd ((hTopIff _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem nextNonunitOrEnd_eq_of_top_iff (s : BlowupSequence2 X) (t : BlowupSequence2 Y)
    (hlen : s.length = t.length)
    (hTopIff : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.nextNonunitOrEnd a = t.nextNonunitOrEnd a := by
  refine le_antisymm (nextNonunitOrEnd_le_of_top_iff s t hlen hTopIff a) ?_
  refine nextNonunitOrEnd_le_of_top_iff t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (hTopIff i hi').symm

theorem retainedIndex_eq_of_top_iff (s : BlowupSequence2 X) (t : BlowupSequence2 Y)
    (hlen : s.length = t.length)
    (hTopIff : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.retainedIndex = t.retainedIndex := by
  funext j
  induction j with
  | zero =>
      rw [retained_index_zero, retained_index_zero]
      exact nextNonunitOrEnd_eq_of_top_iff s t hlen hTopIff 0
  | succ j ih =>
      rw [retained_index_succ, retained_index_succ, ih]
      exact nextNonunitOrEnd_eq_of_top_iff s t hlen hTopIff _

private theorem trimmedLength_le_of_retainedIndex_eq (s : BlowupSequence2 X) (t : BlowupSequence2 Y)
    (hlen : s.length = t.length) (hRetainedEq : s.retainedIndex = t.retainedIndex) :
    s.trimmedLength ≤ t.trimmedLength := by
  by_contra hc
  push Not at hc
  have h1 : s.retainedIndex t.trimmedLength < s.length := s.retained_index_lt_length hc
  have h2 : t.length ≤ t.retainedIndex t.trimmedLength := t.length_le_retained_trimmed_length
  rw [← hRetainedEq, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem trimmedLength_eq_of_top_iff (s : BlowupSequence2 X) (t : BlowupSequence2 Y)
    (hlen : s.length = t.length)
    (hTopIff : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.trimmedLength = t.trimmedLength := by
  have hRetainedEq : s.retainedIndex = t.retainedIndex := retainedIndex_eq_of_top_iff s t hlen hTopIff
  exact le_antisymm (trimmedLength_le_of_retainedIndex_eq s t hlen hRetainedEq)
    (trimmedLength_le_of_retainedIndex_eq t s hlen.symm hRetainedEq.symm)

end BlowupSequence2

private theorem inv_preimage_of_preimage_eq {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem exists_comap_subscheme_iso2 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.exists_subscheme_iso_of_iso e (D.comap π)

private theorem exists_off_center_iso {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (totalTransformOffCenter (e ≫ π) Z D).toScheme ⟶
        (totalTransformOffCenter π Z D).toScheme,
      IsIso φ ∧ φ ≫ offCenterInclusion π Z D
        = offCenterInclusion (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, hMuIso, hMuComp⟩ := exists_comap_subscheme_iso2 e π D
  have := hMuIso
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) hMuComp
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have hLevelSet : ⇑μ.base ⁻¹' ((totalTransformOffCenter π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((totalTransformOffCenter (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [coe_total_transform_off_center, coe_total_transform_off_center, hbase, hsupp]
  have hPreimageMu : μ ⁻¹ᵁ (totalTransformOffCenter π Z D)
      = totalTransformOffCenter (e ≫ π) Z D := TopologicalSpace.Opens.ext hLevelSet
  have hPreimageInvMu : (inv μ) ⁻¹ᵁ (totalTransformOffCenter (e ≫ π) Z D)
      = totalTransformOffCenter π Z D := inv_preimage_of_preimage_eq μ hPreimageMu
  refine ⟨μ.resLE (totalTransformOffCenter π Z D) (totalTransformOffCenter (e ≫ π) Z D)
      hPreimageMu.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (totalTransformOffCenter (e ≫ π) Z D)
      (totalTransformOffCenter π Z D) hPreimageInvMu.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (totalTransformOffCenter (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (totalTransformOffCenter π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [off_center_inclusion_def, off_center_inclusion_def, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, hMuComp, ← Category.assoc]

theorem strictTransformIdeal_top_center {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (offCenterInclusion π ⊤ D)] :
    strictTransformIdeal π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((totalTransformOffCenter π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [coe_total_transform_off_center, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (totalTransformOffCenter π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (totalTransformOffCenter π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (totalTransformOffCenter π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (totalTransformOffCenter π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [strict_ideal_eq_off_center_ker, off_center_inclusion_def,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem strictTransformIdeal_precomp_iso {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (hBlowup4 : isBlowup π Z) :
    strictTransformIdeal (e ≫ π) Z D = (strictTransformIdeal π Z D).comap e := by
  have : QuasiCompact (offCenterInclusion (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (offCenterInclusion (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, hPhiIso, hPhiComp2⟩ := exists_off_center_iso e π Z D
  have := hPhiIso
  have hKer : (offCenterInclusion (e ≫ π) Z D ≫ e).ker
      = (offCenterInclusion π Z D).ker :=
    ker_eq_of_iso_factorization _ _ φ hPhiComp2
  have h2 := comap_ker_comp_open_immersion (offCenterInclusion (e ≫ π) Z D) e
  rw [strict_ideal_eq_off_center_ker, strict_ideal_eq_off_center_ker, ← h2, hKer]

end SchemeGeometry
