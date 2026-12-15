/- Reading edition
Derives nontriviality of center ideals from compatibility with identity restrictions and
establishes the descended compatibility principle for affine blowup sequence rules.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineEtaleCoversAfterFieldExtension
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.T.TrimmingUnitCentersFunctoriality
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem not_mem_support_comap_top {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem center_ne_top_of_identity_compat {X : Scheme.{u}} (s : BlowupSequence2 X)
    (h : isPullbackAfterOmittingEmptyCenters (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have hLeIndex : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have hIndexAddLe : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have hIndexEqSelf : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := hLeIndex i hi
    have h2 := hIndexAddLe (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, hIndexEqSelf i hi.le⟩
  rw [hc] at hx
  exact not_mem_support_comap_top _ x hx

theorem AffineBlowupSequenceRule.center_ne_top_of_open_compat (B : AffineBlowupSequenceRule.{u}) (hB : AffineOpenImmersionCompatibility B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  center_ne_top_of_identity_compat (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem descended_rule_compatibility (B : AffineBlowupSequenceRule.{u}) : DescendedRuleCompatibilityPrinciple B := by
  intro hOpenImmersion hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, hAffine, hWSpec10, hgSmooth, hgFlatPrime, hChartEtale, hLocalMap2, hLocalComp, hLocalCompat, hLocalBound15, hLocalSpec9, hGet,
    hSource4, hTarget4, hMapCompat2⟩ := exists_affine_etale_cover_base_change X f K
  have := hAffine
  have := hWSpec10
  have := hgSmooth
  have := hgFlatPrime
  have := hChartEtale
  have := hLocalMap2
  have := hLocalComp
  have := hLocalCompat
  have := hLocalBound15
  have := hLocalSpec9
  have := hGet
  have := hSource4
  have h0 : IsSequencePullback (baseChangeProjection f K)
      ((F k X f).flatPullback (baseChangeProjection f K)) (F k X f) :=
    is_sequence_pullback_flat_pullback _ _
  have hw : IsSequencePullback g
      (((F k X f).flatPullback (baseChangeProjection f K)).flatPullback g)
      ((F k X f).flatPullback (baseChangeProjection f K)) :=
    is_sequence_pullback_flat_pullback _ _
  have hcomp := hw.comp h0
  rw [hMapCompat2] at hcomp
  have htMemW : IsSequencePullback c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have weightedDegreeBudget : IsSequencePullback (baseChangeProjection (c ≫ f) K)
      (B K (baseChange2 (c ≫ f) K) (baseChangeStructureMap (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have hCompUnique := hcomp.unique2 (weightedDegreeBudget.comp htMemW)
  have hNeTop8 := AffineBlowupSequenceRule.center_ne_top_of_open_compat B hOpenImmersion K (baseChange2 (c ≫ f) K)
      (baseChangeStructureMap (c ≫ f) K)
  have hExpandEq := (BlowupSequence2.IsSequenceIso.trimUnitCenters hCompUnique).trans (BlowupSequence2.trim_iso_of_centers_ne_top _ hNeTop8)
  have h₂ : IsSequencePullback g (B K (baseChange2 (c ≫ f) K) (baseChangeStructureMap (c ≫ f) K))
      (F K (baseChange2 f K) (baseChangeStructureMap f K)) :=
    hF K (baseChange2 f K) (baseChangeStructureMap f K) (baseChange2 (c ≫ f) K)
      (baseChangeStructureMap (c ≫ f) K) g hTarget4 AlgebraicGeometry.Surjective.surj
  have hdesc := IsSequencePullback.exists_factor_of_surjective hw.trimUnitCenters h₂ hExpandEq
  exact h0.trim_unit_centers.of_equiv3 hdesc

end SchemeGeometry

end
