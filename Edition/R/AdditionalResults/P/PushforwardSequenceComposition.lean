/- Reading edition
Proves pushforward relations of blowup sequences along closed immersions compose under
Noetherian hypotheses and are invariant under isomorphisms of sequences, via a kernel
identity for composites.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.StrictTransformClosedImmersionPushforward
import R.AdditionalResults.B.BlowupSequencePushforwardIsomorphisms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace IsSequencePushforward

private theorem ker_comp_eq_ker_subscheme_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (ker_comp_eq_pushforward f g).trans (pushforwardIdeal_eq_ker g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : BlowupSequence2 Y} {t : BlowupSequence2 H} {u : BlowupSequence2 X}
    (hNoetherianT2 : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.modelOver i))
    (hNoetherianU : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.modelOver i))
    (hst : IsSequencePushforward σ s t) (htu : IsSequencePushforward ρ t u) :
    IsSequencePushforward (σ ≫ ρ) s u := by
  obtain ⟨hTowerA, a, hIndexBound8, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨hTowerB, b, hStepBound7, hBaseCoordNeZero, hbSqrt, hbc, hbAux⟩ := htu
  refine ⟨hTowerA.trans hTowerB, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hILe6 : i ≤ t.length := by omega
    have := hIndexBound8 i hi
    have := hStepBound7 i hILe6
    show IsClosedImmersion (a i hi ≫ b i hILe6)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, hBaseCoordNeZero, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have hILe6 : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) hILe6) ≫ u.stepMap2 i
      = s.stepMap2 i ≫ (a i hi.le ≫ b i hILe6.le)
    rw [Category.assoc, hbSqrt i hILe6, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have hILe6 : i < t.length := by omega
    have := hIndexBound8 i hi.le
    have := hStepBound7 i hILe6.le
    show u.center i = pushforwardIdeal (a i hi.le ≫ b i hILe6.le) (s.center i)
    rw [hbc i hILe6, hac i hi, pushforwardIdeal_comp]
  · intro i hi
    have hILe6 : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := hStepBound7 i hILe6.le
    have := hStepBound7 (i + 1) hILe6
    have := hIndexBound8 i hi.le
    have := hIndexBound8 (i + 1) hi
    have := hNoetherianT2 (i + 1) hILe6
    have := hNoetherianU (i + 1) hiu
    have hKerStep : Scheme.Hom.ker (b (i + 1) hILe6)
        = strictTransformIdeal (u.stepMap2 i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i hILe6.le))
            (Scheme.Hom.ker (b i hILe6.le)) := by
      rw [hbAux i hILe6, hbc i hILe6, pushforwardIdeal_eq_ker]
    have key := ker_strict_transform_subscheme_comp (b i hILe6.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.stepMap2 i) (u.stepMap2 i) (b (i + 1) hILe6)
      (hbSqrt i hILe6) hKerStep
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) hILe6)
        = Scheme.Hom.ker ((strictTransformIdeal (t.stepMap2 i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) hILe6) := by
      rw [ker_comp_eq_ker_subscheme_comp, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i hILe6.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i hILe6.le) :=
      ker_comp_eq_ker_subscheme_comp _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i hILe6.le) := by
      rw [hbc i hILe6, pushforwardIdeal_eq_ker]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) hILe6)
      = strictTransformIdeal (u.stepMap2 i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i hILe6.le))
    rw [hL, key, hC, hD]

theorem of_iso_left {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : BlowupSequence2 S} {t : BlowupSequence2 X}
    (hs : s.IsSequenceIso s') (h : IsSequencePushforward j s t) :
    IsSequencePushforward j s' t := by
  obtain ⟨hlen, e, h0, hSucc3, hce⟩ := hs
  have hpb : IsSequencePullback (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.stepMap2 i
          = s'.stepMap2 i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, hSucc3 i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.stepMap2 i) (s.stepMap2 i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : pushforwardIdeal (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = pushforwardIdeal (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [pushforward_ideal_comap_eq] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, pushforward_ideal_eq_comap_inv, h2]
  exact IsSequencePushforward.comp_iso (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem of_iso_both {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : BlowupSequence2 S} {t t' : BlowupSequence2 X}
    (hs : s.IsSequenceIso s') (ht : t.IsSequenceIso t') (h : IsSequencePushforward j s t) :
    IsSequencePushforward j s' t' :=
  IsSequencePushforward.of_equiv3 j (of_iso_left j hs h) ht

end IsSequencePushforward

end SchemeGeometry
