/- Reading edition
Uses blowup restriction and Noetherian preservation hypotheses to push a blowup sequence
along a closed immersion, identifying successive embedding ideals with strict transforms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def BlowupPreservesNoetherian : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), isBlowup π Z → AlgebraicGeometry.IsNoetherian X'

structure PushforwardStage {S : Scheme.{u}} (s : BlowupSequenceData S) (n : ℕ) : Type (u + 1) where
  scheme3 : Scheme.{u}
  emb : s.obj n ⟶ scheme3
  finiteType2 : AlgebraicGeometry.IsClosedImmersion emb
  succLe : n ≤ s.length → AlgebraicGeometry.IsNoetherian scheme3

private theorem initial_embedding_closed_immersion {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : BlowupSequenceData S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem chosen_blowup_is_noetherian (hno : BlowupPreservesNoetherian.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (exists_tangent_cone Z) := by
  have := hA
  exact hno A (exists_tangent_cone Z) (exists_tangent_cone.proj Z) Z (exists_tangent_cone.proj_isBlowup Z)

private theorem comap_pushforward_ideal_eq {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (pushforwardIdeal σ J).comap σ = J := by
  have h : pushforwardIdeal σ J = J.map σ := rfl
  rw [h]
  exact comap_map_of_closed_immersion σ J

private theorem preimage_support_subset_comap_support {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem exists_blowup_strict_transform_embedding (hres : BlowupRestrictionProperty.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : isBlowup f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ exists_tangent_cone (pushforwardIdeal σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ exists_tangent_cone.proj (pushforwardIdeal σ J) = f ≫ σ ∧
      τ.ker = strictTransformIdeal (exists_tangent_cone.proj (pushforwardIdeal σ J)) (pushforwardIdeal σ J) σ.ker := by
  have hπ : isBlowup (exists_tangent_cone.proj (pushforwardIdeal σ J)) (pushforwardIdeal σ J) :=
    exists_tangent_cone.proj_isBlowup _
  have hcomap : (pushforwardIdeal σ J).comap σ = J := comap_pushforward_ideal_eq σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((pushforwardIdeal σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (preimage_support_subset_comap_support σ (pushforwardIdeal σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, hRegular2, hPsiContDiff⟩ := hres A (exists_tangent_cone (pushforwardIdeal σ J)) S' σ
    (exists_tangent_cone.proj (pushforwardIdeal σ J)) (pushforwardIdeal σ J) hπ hsupp
  rw [hcomap] at hPsiContDiff
  have hab : hPsiContDiff.lift f hf.1 ≫ ψ = f := hPsiContDiff.closed_immersion_lift_comp f hf.1
  have hba : hf.lift ψ hPsiContDiff.1 ≫ f = ψ := hf.closed_immersion_lift_comp ψ hPsiContDiff.1
  have hProductEq7 : hPsiContDiff.lift f hf.1 ≫ hf.lift ψ hPsiContDiff.1 = 𝟙 S'' := by
    refine hf.lift_injective3 hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have hIdentity11 : hf.lift ψ hPsiContDiff.1 ≫ hPsiContDiff.lift f hf.1 = 𝟙 _ := by
    refine hPsiContDiff.lift_injective3 hPsiContDiff.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (hPsiContDiff.lift f hf.1) := ⟨⟨hf.lift ψ hPsiContDiff.1, hProductEq7, hIdentity11⟩⟩
  refine ⟨hPsiContDiff.lift f hf.1 ≫
      (strictTransformIdeal (exists_tangent_cone.proj (pushforwardIdeal σ J)) (pushforwardIdeal σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← hRegular2, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem exists_next_stage_embedding (hres : BlowupRestrictionProperty.{u})
    (resolution3 : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ exists_tangent_cone (pushforwardIdeal σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ exists_tangent_cone.proj (pushforwardIdeal σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = strictTransformIdeal (exists_tangent_cone.proj (pushforwardIdeal σ (s.center n)))
          (pushforwardIdeal σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact exists_blowup_strict_transform_embedding hres σ (s.center n) (s.map n) (s.stepSpec n hn) hc

private def nextStageEmbedding (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ exists_tangent_cone (pushforwardIdeal σ (s.center n)) :=
  (exists_next_stage_embedding hres hno s n hn A σ hσ hA hc).choose

private theorem next_stage_embedding_closed_immersion (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (nextStageEmbedding hres hno s n hn A σ hσ hA hc) :=
  (exists_next_stage_embedding hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem next_stage_embedding_comp_proj (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    nextStageEmbedding hres hno s n hn A σ hσ hA hc ≫ exists_tangent_cone.proj (pushforwardIdeal σ (s.center n)) =
      s.map n ≫ σ :=
  (exists_next_stage_embedding hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem next_stage_embedding_ker (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (nextStageEmbedding hres hno s n hn A σ hσ hA hc).ker =
      strictTransformIdeal (exists_tangent_cone.proj (pushforwardIdeal σ (s.center n)))
        (pushforwardIdeal σ (s.center n)) σ.ker :=
  (exists_next_stage_embedding hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def initialPushforwardStage {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) : PushforwardStage s 0 where
  scheme3 := X
  emb := s.isoZero.hom ≫ ι
  finiteType2 := initial_embedding_closed_immersion ι s
  succLe := fun _ => inferInstance

private def pushforwardStageStep (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : PushforwardStage s n) :
    Σ t : PushforwardStage s (n + 1), (t.scheme3 ⟶ st.scheme3) :=
  if h : n < s.length then
    ⟨{ scheme3 := exists_tangent_cone (pushforwardIdeal st.emb (s.center n))
       emb := nextStageEmbedding hres hno s n h st.scheme3 st.emb st.finiteType2
         (st.succLe (Nat.le_of_lt h)) (hCenterEq4 n h)
       finiteType2 := next_stage_embedding_closed_immersion hres hno s n h st.scheme3 st.emb
         st.finiteType2 (st.succLe (Nat.le_of_lt h)) (hCenterEq4 n h)
       succLe := fun _ =>
         chosen_blowup_is_noetherian hno (st.succLe (Nat.le_of_lt h))
           (pushforwardIdeal st.emb (s.center n)) },
     exists_tangent_cone.proj (pushforwardIdeal st.emb (s.center n))⟩
  else
    ⟨{ scheme3 := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       finiteType2 := inferInstance
       succLe := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem pushforward_stage_step_is_blowup (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : PushforwardStage s n) (h : n < s.length) :
    isBlowup (pushforwardStageStep hres hno s hCenterEq4 n st).2 (pushforwardIdeal st.emb (s.center n)) := by
  unfold pushforwardStageStep
  rw [dif_pos h]
  exact exists_tangent_cone.proj_isBlowup _

private theorem pushforward_stage_step_commutes (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : PushforwardStage s n) :
    (pushforwardStageStep hres hno s hCenterEq4 n st).1.emb ≫ (pushforwardStageStep hres hno s hCenterEq4 n st).2 =
      s.map n ≫ st.emb := by
  unfold pushforwardStageStep
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact next_stage_embedding_comp_proj hres hno s n h st.scheme3 st.emb st.finiteType2
      (st.succLe (Nat.le_of_lt h)) (hCenterEq4 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem pushforward_stage_step_ker (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) {S : Scheme.{u}} (s : BlowupSequenceData S)
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : PushforwardStage s n) (h : n < s.length) :
    (pushforwardStageStep hres hno s hCenterEq4 n st).1.emb.ker =
      strictTransformIdeal (pushforwardStageStep hres hno s hCenterEq4 n st).2
        (pushforwardIdeal st.emb (s.center n)) st.emb.ker := by
  unfold pushforwardStageStep
  rw [dif_pos h]
  exact next_stage_embedding_ker hres hno s n h st.scheme3 st.emb st.finiteType2
    (st.succLe (Nat.le_of_lt h)) (hCenterEq4 n h)

private def pushforwardStage {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, PushforwardStage s n := fun n =>
  Nat.rec (motive := fun n => PushforwardStage s n) (initialPushforwardStage ι s)
    (fun m st => (pushforwardStageStep hres hno s hCenterEq4 m st).1) n

private def pushforwardStageMap {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (pushforwardStage ι s hres hno hCenterEq4 (n + 1)).scheme3 ⟶ (pushforwardStage ι s hres hno hCenterEq4 n).scheme3 :=
  (pushforwardStageStep hres hno s hCenterEq4 n (pushforwardStage ι s hres hno hCenterEq4 n)).2

private theorem pushforward_stage_map_is_blowup {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    isBlowup (pushforwardStageMap ι s hres hno hCenterEq4 n)
      (pushforwardIdeal (pushforwardStage ι s hres hno hCenterEq4 n).emb (s.center n)) :=
  pushforward_stage_step_is_blowup hres hno s hCenterEq4 n (pushforwardStage ι s hres hno hCenterEq4 n) hn

def pushforwardBlowupSequence {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : BlowupSequenceData X where
  length := s.length
  obj := fun n => (pushforwardStage ι s hres hno hCenterEq4 n).scheme3
  map := fun n => pushforwardStageMap ι s hres hno hCenterEq4 n
  isoZero := Iso.refl X
  center := fun n => pushforwardIdeal (pushforwardStage ι s hres hno hCenterEq4 n).emb (s.center n)
  stepSpec := fun n hn => pushforward_stage_map_is_blowup ι s hres hno hCenterEq4 n hn

def pushforwardStageEmbedding {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (pushforwardBlowupSequence ι s hres hno hCenterEq4).obj n :=
  (pushforwardStage ι s hres hno hCenterEq4 n).emb

@[simp]
theorem pushforward_blowup_sequence_length {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (pushforwardBlowupSequence ι s hres hno hCenterEq4).length = s.length := rfl

theorem pushforward_blowup_sequence_obj_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (pushforwardBlowupSequence ι s hres hno hCenterEq4).obj 0 = X := rfl

theorem pushforward_blowup_sequence_iso_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (pushforwardBlowupSequence ι s hres hno hCenterEq4).isoZero = Iso.refl X := rfl

@[simp]
theorem pushforward_blowup_sequence_center {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (pushforwardBlowupSequence ι s hres hno hCenterEq4).center n =
      pushforwardIdeal (pushforwardStageEmbedding ι s hres hno hCenterEq4 n) (s.center n) := rfl

theorem pushforward_stage_is_noetherian {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((pushforwardBlowupSequence ι s hres hno hCenterEq4).obj n) :=
  (pushforwardStage ι s hres hno hCenterEq4 n).succLe hn

theorem pushforward_stage_embedding_closed {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (pushforwardStageEmbedding ι s hres hno hCenterEq4 n) :=
  (pushforwardStage ι s hres hno hCenterEq4 n).finiteType2

theorem pushforward_stage_embedding_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    pushforwardStageEmbedding ι s hres hno hCenterEq4 0 = s.isoZero.hom ≫ ι := rfl

theorem pushforward_stage_embedding_commutes {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    pushforwardStageEmbedding ι s hres hno hCenterEq4 (n + 1) ≫ (pushforwardBlowupSequence ι s hres hno hCenterEq4).map n =
      s.map n ≫ pushforwardStageEmbedding ι s hres hno hCenterEq4 n :=
  pushforward_stage_step_commutes hres hno s hCenterEq4 n (pushforwardStage ι s hres hno hCenterEq4 n)

theorem pushforward_stage_embedding_ker_succ {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (pushforwardStageEmbedding ι s hres hno hCenterEq4 (n + 1)).ker =
      strictTransformIdeal ((pushforwardBlowupSequence ι s hres hno hCenterEq4).map n)
        ((pushforwardBlowupSequence ι s hres hno hCenterEq4).center n)
        (pushforwardStageEmbedding ι s hres hno hCenterEq4 n).ker :=
  pushforward_stage_step_ker hres hno s hCenterEq4 n (pushforwardStage ι s hres hno hCenterEq4 n) hn

theorem pushforward_blowup_sequence_spec {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    IsSequencePushforward ι s.toBlowupSequence (pushforwardBlowupSequence ι s hres hno hCenterEq4).toBlowupSequence := by
  refine ⟨rfl, ⟨fun i _ => pushforwardStageEmbedding ι s hres hno hCenterEq4 i,
    fun i _ => pushforward_stage_embedding_closed ι s hres hno hCenterEq4 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show pushforwardStageEmbedding ι s hres hno hCenterEq4 (i + 1) ≫
        (pushforwardBlowupSequence ι s hres hno hCenterEq4).toBlowupSequence.stepMap2 i =
      s.toBlowupSequence.stepMap2 i ≫ pushforwardStageEmbedding ι s hres hno hCenterEq4 i
    rw [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.toBlowupSequence_stepMap]
    exact pushforward_stage_embedding_commutes ι s hres hno hCenterEq4 i
  · intro i _
    rfl
  · intro i hi
    show (pushforwardStageEmbedding ι s hres hno hCenterEq4 (i + 1)).ker =
      strictTransformIdeal ((pushforwardBlowupSequence ι s hres hno hCenterEq4).toBlowupSequence.stepMap2 i)
        ((pushforwardBlowupSequence ι s hres hno hCenterEq4).toBlowupSequence.center i)
        (pushforwardStageEmbedding ι s hres hno hCenterEq4 i).ker
    rw [BlowupSequenceData.toBlowupSequence_stepMap]
    exact pushforward_stage_embedding_ker_succ ι s hres hno hCenterEq4 i hi

end SchemeGeometry
