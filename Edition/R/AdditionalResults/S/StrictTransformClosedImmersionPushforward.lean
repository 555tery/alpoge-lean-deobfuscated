/- Reading edition
Uses kernel descriptions of ideal pushforwards to prove compatibility of strict transforms
with closed immersions when the lifted immersion has the prescribed strict transform
kernel.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformAwayFromCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem comap_eq_ker_of_factorization {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (hLift54 : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [hLift54, Category.id_comp]
  obtain ⟨e, hFst2, heSnd⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have hSndComp : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, hLift54, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, heSnd, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hFst2, hSndComp, Category.id_comp]
    · rw [Category.assoc, heSnd, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (ker_eq_of_iso_factorization lam (Limits.pullback.fst j I.subschemeι) e hFst2).symm

theorem map_eq_ker_subscheme_comp {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem ker_subscheme_comp_of_comap {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    comap_eq_ker_of_factorization j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem map_comap_of_ker_le {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [map_eq_ker_subscheme_comp j (L.comap j),
    ker_subscheme_comp_of_comap j L hL (L.comap j) rfl]

theorem map_eq_of_eq_comap_of_ker_le {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [map_eq_ker_subscheme_comp j K, ker_subscheme_comp_of_comap j L hL K hK]

theorem strict_transform_ideal_eq_ker2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    strictTransformIdeal π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (exceptionalComplement π Z))).subschemeι ≫
          Scheme.Opens.ι (exceptionalComplement π Z)) := by
  rw [strict_transform_ideal_eq_ker, strict_transform_inclusion_eq, strict_transform_open_eq,
    ← exceptional_complement_eq]
  exact ker_open_subscheme_eq_restricted_ker (D.comap π) (exceptionalComplement π Z)

theorem preimage_exceptional_complement {A A' A₁ AOnePrime : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : AOnePrime ⟶ A') (j₁ : A₁ ⟶ AOnePrime)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      exceptionalComplement π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← map_eq_ker_subscheme_comp, comap_map_of_closed_immersion]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set AOnePrime)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set AOnePrime)ᶜ := rfl
  rw [h1, coe_exceptional_complement, h2, Set.preimage_compl]

private theorem map_restricted_subscheme_ker {A A' A₁ AOnePrime : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : AOnePrime ⟶ A') (j₁ : A₁ ⟶ AOnePrime) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : AOnePrime.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (hRestrictedKer : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have hIteratedComap :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← map_eq_ker_subscheme_comp j D, comap_map_of_closed_immersion j D]
  have hCompatEq : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, hCompatEq,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    ker_subscheme_comp_of_comap (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) hRestrictedKer
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) hIteratedComap.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem ker_strict_transform_subscheme_comp {A A' A₁ AOnePrime : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : AOnePrime ⟶ A') (j₁ : A₁ ⟶ AOnePrime)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian AOnePrime]
    (hsq : j₁ ≫ π' = π ≫ j)
    (hKerEq14 : Scheme.Hom.ker j₁ =
      strictTransformIdeal π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((strictTransformIdeal π Z D).subschemeι ≫ j₁) =
      strictTransformIdeal π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have hDBound2 : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have hOpenEq : j₁ ⁻¹ᵁ exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = exceptionalComplement π Z := preimage_exceptional_complement j Z π π' j₁ hsq
  have hRestrictedKer : Scheme.Hom.ker (j₁ ∣_ exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← comap_ker_eq_restrict_ker j₁
        (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), hKerEq14,
      strict_transform_on_complement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' hDBound2)
  have hMapEq23 : Scheme.Hom.ker ((strictTransformIdeal π Z D).subschemeι ≫ j₁)
      = (strictTransformIdeal π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [hMapEq23, strict_transform_ideal_eq_ker2 π Z D, ← hOpenEq,
    map_restricted_subscheme_ker j D π π' j₁ hsq
      (exceptionalComplement π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) hRestrictedKer]
  exact (strict_transform_ideal_eq_ker2 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem map_strict_transform_ideal {A A' A₁ AOnePrime : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : AOnePrime ⟶ A') (j₁ : A₁ ⟶ AOnePrime)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian AOnePrime]
    (hsq : j₁ ≫ π' = π ≫ j)
    (hKerEq14 : Scheme.Hom.ker j₁ = strictTransformIdeal π' (Z.map j) (Scheme.Hom.ker j)) :
    (strictTransformIdeal π Z D).map j₁ = strictTransformIdeal π' (Z.map j) (D.map j) := by
  have hDataZ : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := map_eq_ker_subscheme_comp j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := map_eq_ker_subscheme_comp j D
  have hT : (strictTransformIdeal π Z D).map j₁
      = Scheme.Hom.ker ((strictTransformIdeal π Z D).subschemeι ≫ j₁) :=
    map_eq_ker_subscheme_comp j₁ (strictTransformIdeal π Z D)
  rw [hT, hD, hDataZ]
  exact ker_strict_transform_subscheme_comp j Z D π π' j₁ hsq (by rw [hKerEq14, hDataZ])

end SchemeGeometry
