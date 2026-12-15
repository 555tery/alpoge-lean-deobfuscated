/- Reading edition
Uses local vanishing of sections to prove that the zero ideal has zero strict transform
and converts sequence pullbacks along isomorphisms into pushforwards.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupSequencePushforwardIsomorphisms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry

private theorem comap_bot_subscheme_iso {X X' : Scheme.{u}} (π : X' ⟶ X) :
    IsIso ((⊥ : X.IdealSheafData).comap π).subschemeι := by
  rw [show (⊥ : X.IdealSheafData).comap π = ⊥ from by simp]
  infer_instance

theorem ker_preimage_inclusion_comp_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens) :
    ((f ⁻¹ᵁ U).ι ≫ f).ker = U.ι.ker := by
  have : IsIso (AlgebraicGeometry.morphismRestrict f U) := inferInstance
  rw [← (isPullback_morphismRestrict f U).w]
  exact Scheme.Hom.ker_comp_of_isIso ..

theorem section_eq_zero_of_locally_zero2 {X : Scheme.{u}} (U : X.Opens)
    (s : X.presheaf.obj (op U))
    (h : ∀ x ∈ U, ∃ V : X.Opens, ∃ hV : V ≤ U, x ∈ V ∧
      X.presheaf.map (homOfLE hV).op s = 0) :
    s = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro x hx
  obtain ⟨V, hV, hxV, hs⟩ := h x hx
  have h1 : X.presheaf.germ V x hxV (X.presheaf.map (homOfLE hV).op s)
      = X.presheaf.germ U x hx s := X.presheaf.germ_res_apply (homOfLE hV) x hxV s
  rw [hs, map_zero] at h1
  show X.presheaf.germ U x hx s = X.presheaf.germ U x hx 0
  rw [map_zero]
  exact h1.symm

private theorem restrict_restrict_section {X : Scheme.{u}} {V V' V'' : X.Opens} (h1 : V' ≤ V) (h2 : V'' ≤ V')
    (s : Γ(X, V)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op s)
      = X.presheaf.map (homOfLE (h2.trans h1)).op s := by
  have hcomp : X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op
      = X.presheaf.map (homOfLE (h2.trans h1)).op := by
    rw [← Functor.map_comp]
    rfl
  exact congrArg (fun φ : Γ(X, V) ⟶ Γ(X, V'') => (ConcreteCategory.hom φ) s) hcomp

private theorem restrict_zero_of_inclusion_zero {X : Scheme.{u}} (W V V' : X.Opens) (s : Γ(X, V))
    (hs : (W.ι.app V).hom s = 0) (h1 : V' ≤ V) (h2 : ∀ y : ↥X, y ∈ V' → y ∈ W) :
    X.presheaf.map (homOfLE h1).op s = 0 := by
  have hT : W.ι ''ᵁ W.ι ⁻¹ᵁ V ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  have hle : V' ≤ W.ι ''ᵁ W.ι ⁻¹ᵁ V := by
    intro y hy
    exact ⟨⟨y, h2 y hy⟩, h1 hy, rfl⟩
  have hZeroTerm : X.presheaf.map (homOfLE hT).op s = 0 := by
    rw [Scheme.Opens.ι_app] at hs
    exact hs
  rw [← restrict_restrict_section hT hle s, hZeroTerm, map_zero]

private theorem basicOpen_algebraMap_eq_restrict {X : Scheme.{u}} {U : X.Opens} (f : Γ(X, U)) (t : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X, X.basicOpen f) t
      = X.presheaf.map (homOfLE (X.basicOpen_le f)).op t := rfl

private theorem basicOpen_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (f : Γ(X, U.1)) (hf : f ∈ I.ideal U) (y : ↥X) (hy : y ∈ X.basicOpen f) :
    y ∉ I.support := by
  intro hmem
  have h1 : y ∈ I.supportSet := hmem
  rw [Scheme.IdealSheafData.mem_supportSet_iff] at h1
  have h2 := h1 U
  rw [Scheme.mem_zeroLocus_iff] at h2
  exact h2 f hf hy

private theorem restrict_zero_of_regular_basicOpen {X : Scheme.{u}} (W V U₀ : X.Opens)
    (hU₀ : IsAffineOpen U₀)
    (s : Γ(X, V)) (hs : (W.ι.app V).hom s = 0)
    (f : Γ(X, U₀)) (hf : f ∈ nonZeroDivisors Γ(X, U₀))
    (hBasicSub2 : ∀ y : ↥X, y ∈ X.basicOpen f → y ∈ W)
    (b : Γ(X, U₀)) (hBasicLe8 : X.basicOpen b ≤ V) :
    X.presheaf.map (homOfLE hBasicLe8).op s = 0 := by
  have hAffineSpace : IsAffineOpen (X.basicOpen b) := hU₀.basicOpen b
  have := hU₀.isLocalization_basicOpen b
  have hBasicLe : X.basicOpen b ≤ U₀ := X.basicOpen_le b
  have hNonZeroDiv : X.presheaf.map (homOfLE hBasicLe).op f ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    have hq : X.presheaf.map (homOfLE hBasicLe).op f
        = algebraMap Γ(X, U₀) Γ(X, X.basicOpen b) f := rfl
    rw [hq]
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers b) Γ(X, X.basicOpen b) hf
  have hbg : X.basicOpen (X.presheaf.map (homOfLE hBasicLe).op f)
      = X.basicOpen b ⊓ X.basicOpen f := by
    rw [Scheme.basicOpen_res]
  have hgV : X.basicOpen (X.presheaf.map (homOfLE hBasicLe).op f) ≤ V :=
    (X.basicOpen_le _).trans hBasicLe8
  have hres : X.presheaf.map (homOfLE hgV).op s = 0 := by
    refine restrict_zero_of_inclusion_zero W V _ s hs hgV ?_
    intro y hy
    rw [hbg] at hy
    exact hBasicSub2 y hy.2
  have := hAffineSpace.isLocalization_basicOpen (X.presheaf.map (homOfLE hBasicLe).op f)
  have hResidue8 : algebraMap Γ(X, X.basicOpen b)
      Γ(X, X.basicOpen (X.presheaf.map (homOfLE hBasicLe).op f))
      (X.presheaf.map (homOfLE hBasicLe8).op s) = 0 := by
    rw [basicOpen_algebraMap_eq_restrict, restrict_restrict_section]
    exact hres
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (X.presheaf.map (homOfLE hBasicLe).op f))
    Γ(X, X.basicOpen (X.presheaf.map (homOfLE hBasicLe).op f))
    (X.presheaf.map (homOfLE hBasicLe8).op s)).mp hResidue8
  obtain ⟨n, hn⟩ := m.2
  have hmem : (m : Γ(X, X.basicOpen b)) ∈ nonZeroDivisors Γ(X, X.basicOpen b) := by
    rw [← hn]
    exact pow_mem hNonZeroDiv n
  refine (mem_nonZeroDivisors_iff.mp hmem).1 (X.presheaf.map (homOfLE hBasicLe8).op s) ?_
  exact hm

theorem isEffectiveCartierIdeal.support_compl_inclusion_ker_bot {X : Scheme.{u}} {I : X.IdealSheafData}
    (h : isEffectiveCartierIdeal I) :
    (Scheme.Opens.ι (X := X) I.support.compl).ker = ⊥ := by
  refine le_antisymm (fun U => ?_) bot_le
  intro s hs
  have hs' : s ∈ RingHom.ker ((Scheme.Opens.ι (X := X) I.support.compl).app U.1).hom :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U hs
  rw [show (⊥ : X.IdealSheafData).ideal U = ⊥ from by simp, Ideal.mem_bot]
  refine section_eq_zero_of_locally_zero2 U.1 s ?_
  intro x hx
  obtain ⟨U₀, f, hxMemUZero, hAffineU2, hIf⟩ := h x
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 U₀.2 x ⟨hx, hxMemUZero⟩
  have hBasicLe8 : X.basicOpen b ≤ U.1 := hab ▸ X.basicOpen_le a
  refine ⟨X.basicOpen b, hBasicLe8, hab ▸ hxa, ?_⟩
  refine restrict_zero_of_regular_basicOpen I.support.compl U.1 U₀.1 U₀.2 s
    (RingHom.mem_ker.mp hs') f hAffineU2 ?_ b hBasicLe8
  intro y hy
  show y ∉ I.support
  refine basicOpen_notMem_support I U₀ f ?_ y hy
  rw [hIf]
  exact Ideal.mem_span_singleton_self f

theorem strictTransformIdeal_bot {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : isBlowup π I) :
    strictTransformIdeal π I (⊥ : X.IdealSheafData) = (⊥ : X'.IdealSheafData) := by
  have := comap_bot_subscheme_iso π
  rw [strict_transform_ideal_eq_ker, strict_transform_inclusion_eq, strict_transform_open_eq]
  exact (ker_preimage_inclusion_comp_iso _ _).trans h.1.support_compl_inclusion_ker_bot

theorem IsSequencePushforward.of_pullback_iso {X' X : Scheme.{u}} (φ : X' ⟶ X)
    [IsIso φ] [IsClosedImmersion φ] {B' : BlowupSequence2 X'} {B : BlowupSequence2 X}
    (h : IsSequencePullback φ B' B) : IsSequencePushforward φ B' B := by
  obtain ⟨hlen, σ, hSigma, hsq, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ B'.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hz : σ 0 hi = B'.isoZero.hom ≫ φ ≫ B.isoZero.inv := by
          rw [← Category.assoc, ← hSigma]
          simp
        rw [hz]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < B'.length := hi
        have := ih hn.le
        exact (hsq n hn).isIso_fst_of_isIso
  refine ⟨hlen, σ, ?_, hSigma, fun i hi => (hsq i hi).w, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    infer_instance
  · intro i hi
    have := hiso i hi.le
    rw [hc i hi, pushforward_ideal_comap_eq]
  · intro i hi
    have hi' : i < B.length := hlen ▸ hi
    have := hiso i hi.le
    have := hiso (i + 1) hi
    rw [Scheme.Hom.ker_eq_bot_of_isIso, Scheme.Hom.ker_eq_bot_of_isIso,
      strictTransformIdeal_bot (B.step_center_spec i hi')]

end SchemeGeometry
