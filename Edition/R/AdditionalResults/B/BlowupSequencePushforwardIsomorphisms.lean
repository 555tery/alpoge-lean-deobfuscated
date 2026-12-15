/- Reading edition
Shows that ideal pushforwards commute with strict transforms across compatible
isomorphisms and transports blowup sequence pushforwards along source and target
isomorphisms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem comap_iso_eq_ker_comp_inv2 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem pushforward_ideal_eq_comap_inv {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    pushforwardIdeal f J = J.comap (inv f) := by
  rw [pushforwardIdeal_eq_ker, comap_iso_eq_ker_comp_inv2 (inv f) J, IsIso.inv_inv]

theorem pushforward_ideal_comap_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    pushforwardIdeal f (I.comap f) = I := by
  rw [pushforward_ideal_eq_comap_inv, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem comap_pushforward_ideal_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (pushforwardIdeal f J).comap f = J := by
  rw [pushforward_ideal_eq_comap_inv, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem ker_comp_eq_pushforward {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = pushforwardIdeal w g.ker := by
  rw [pushforwardIdeal_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem exists_subscheme_iso_of_comap_iso {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [ker_comp_eq_pushforward, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      pushforward_ideal_comap_eq]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [ker_comp_eq_pushforward, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      pushforward_ideal_eq_comap_inv, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem pushforward_comp_iso_comap {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    pushforwardIdeal (w ≫ g) (I.comap w) = pushforwardIdeal g I := by
  obtain ⟨θ, hθ⟩ := exists_subscheme_iso_of_comap_iso w I
  rw [pushforwardIdeal_eq_ker (w ≫ g) (I.comap w), pushforwardIdeal_eq_ker g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem comap_support_compl_eq_preimage {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem opens_map_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem opens_map_id_eq {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem exists_open_iso_of_preimage_eq {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (hVPreimage : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [hVPreimage, opens_map_comp_eq]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, opens_map_id_eq])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq hVPreimage),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem ker_eq_of_iso_over {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem pushforward_strict_transform {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    pushforwardIdeal u₁ (strictTransformIdeal φ Z D)
      = strictTransformIdeal ψ (pushforwardIdeal u Z) (pushforwardIdeal u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hExpFactor : ∀ I : X.IdealSheafData,
      (pushforwardIdeal u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [pushforward_ideal_eq_comap_inv,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := exists_subscheme_iso_of_comap_iso (inv u₁) (D.comap φ)
  have hVPreimage : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [comap_support_compl_eq_preimage, ← opens_map_comp_eq, ← opens_map_comp_eq, hθ]
  obtain ⟨c, hc⟩ := exists_open_iso_of_preimage_eq θ _ _ hVPreimage
  rw [strict_transform_ideal_eq_ker, strict_transform_ideal_eq_ker, strict_transform_inclusion_eq,
    strict_transform_inclusion_eq, strict_transform_open_eq, strict_transform_open_eq,
    hExpFactor Z, hExpFactor D, ← ker_comp_eq_pushforward]
  refine ker_eq_of_iso_over c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace IsSequencePushforward

theorem of_equiv3 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (h : IsSequencePushforward j sourceSeq B) (he : B.IsSequenceIso B') :
    IsSequencePushforward j sourceSeq B' := by
  obtain ⟨hlen, σ, hci, h0, hComm18, hCenterEq6, hBoundary11⟩ := h
  obtain ⟨hLenEq, e, he0, heComm, heCenter⟩ := he
  have hSuccCompat : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.stepMap2 i = B.stepMap2 i ≫ (e i hq).hom :=
    fun i hp _ => heComm i hp
  have hStepCompat : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => heCenter i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = sourceSeq.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have hBLe5 : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) hBLe5).hom) ≫ B'.stepMap2 i
        = sourceSeq.stepMap2 i ≫ (σ i hi.le ≫ (e i hBLe5.le).hom) := by
      rw [Category.assoc, hSuccCompat i hBLe5 hBLe5.le, ← Category.assoc, hComm18 i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have hBLe5 : i < B.length := by omega
    have hgoal : pushforwardIdeal (σ i hi.le ≫ (e i hBLe5.le).hom) (sourceSeq.center i) = B'.center i := by
      rw [pushforwardIdeal_comp, ← hCenterEq6 i hi, ← hStepCompat i hBLe5 hBLe5.le,
        pushforward_ideal_comap_eq]
    exact hgoal.symm
  · intro i hi
    have hBLe5 : i < B.length := by omega
    have hInvariant3 : pushforwardIdeal (e i hBLe5.le).hom (B.center i) = B'.center i := by
      rw [← hStepCompat i hBLe5 hBLe5.le, pushforward_ideal_comap_eq]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) hBLe5).hom).ker
        = strictTransformIdeal (B'.stepMap2 i) (B'.center i)
            ((σ i hi.le ≫ (e i hBLe5.le).hom).ker) := by
      rw [ker_comp_eq_pushforward, hBoundary11 i hi,
        pushforward_strict_transform (B.stepMap2 i) (B'.stepMap2 i)
          (e i hBLe5.le).hom (e (i + 1) hBLe5).hom (hSuccCompat i hBLe5 hBLe5.le) (B.center i)
          ((σ i hi.le).ker),
        hInvariant3, ker_comp_eq_pushforward]
    exact hgoal

theorem comp_iso {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {sourceSequence : BlowupSequence2 S'} {sourceSeq : BlowupSequence2 S} {B : BlowupSequence2 X}
    (hpb : IsSequencePullback e sourceSequence sourceSeq) (h : IsSequencePushforward j sourceSeq B) :
    IsSequencePushforward j' sourceSequence B := by
  obtain ⟨hLenEq, τ, hTauNonneg, hTauComm, hTauCenter⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, hComm18, hCenterEq6, hBoundary11⟩ := h
  have hTauNonneg2 : ∀ hp : (0 : ℕ) ≤ sourceSequence.length,
      τ 0 hp ≫ sourceSeq.isoZero.hom = sourceSequence.isoZero.hom ≫ e := fun _ => hTauNonneg
  have hiso : ∀ (i : ℕ) (hi : i ≤ sourceSequence.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hzAux : τ 0 hi = sourceSequence.isoZero.hom ≫ e ≫ sourceSeq.isoZero.inv := by
          rw [← Category.assoc, ← hTauNonneg2 hi]
          simp
        rw [hzAux]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < sourceSequence.length := by omega
        have := ih (by omega)
        exact (hTauComm n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = sourceSequence.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, hTauNonneg, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < sourceSeq.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.stepMap2 i
        = sourceSequence.stepMap2 i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, hComm18 i hiS, ← Category.assoc, (hTauComm i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < sourceSeq.length := by omega
    have := hiso i hi.le
    have hgoal : pushforwardIdeal (τ i hi.le ≫ σ i hiS.le) (sourceSequence.center i) = B.center i := by
      rw [hTauCenter i hi, hCenterEq6 i hiS]
      exact pushforward_comp_iso_comap (τ i hi.le) (σ i hiS.le) (sourceSeq.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < sourceSeq.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = strictTransformIdeal (B.stepMap2 i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact hBoundary11 i hiS
    exact hgoal

theorem of_length_zero2 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (sourceSeq : BlowupSequence2 S) (B : BlowupSequence2 X)
    (hS : sourceSeq.length = 0) (hX : B.length = 0) :
    IsSequencePushforward j sourceSeq B := by
  have key : ∀ i : ℕ, i ≤ sourceSeq.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg sourceSeq.modelOver (key i hi)) ≫ sourceSeq.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.modelOver (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem of_target_sequence_iso {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (he : B.IsSequenceIso B') (h : IsSequencePushforward j sourceSeq B) :
    IsSequencePushforward j sourceSeq B' :=
  of_equiv3 j h he

end IsSequencePushforward

end SchemeGeometry
