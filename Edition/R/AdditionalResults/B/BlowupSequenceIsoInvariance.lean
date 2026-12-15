/- Reading edition
Proves isomorphism of blowup sequences is symmetric and transitive, yields an isomorphism
of top schemes, and transfers the resolution property, using ring isomorphism lemmas on
vanishing ideals and regular parameter systems.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem mem_specMap_asIdeal {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem vanishingIdeal_preimage_iso {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (mem_specMap_asIdeal (inv φ) p _).mp ((mem_specMap_asIdeal φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (mem_specMap_asIdeal φ _ a).mpr ?_
      refine (mem_specMap_asIdeal (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (mem_specMap_asIdeal (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (mem_specMap_asIdeal φ q a).mp (ha _ hq)

private theorem vanishingIdeal_preimage_affine_iso {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have hFromSpec : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (vanishingIdeal_preimage_iso (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (hFromSpec z)))

private theorem map_mem_maximalIdeal_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem regularParams_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : isRegularSystemOfParameters R n x) :
    isRegularSystemOfParameters S n (fun i => e (x i)) := by
  obtain ⟨hSpan, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine map_mem_maximalIdeal_of_ringEquiv e ?_
    rw [← hSpan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hControl4 : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := map_mem_maximalIdeal_of_ringEquiv e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [hSpan]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle hControl4, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem regularParams_congr {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : isRegularSystemOfParameters R n y) :
    isRegularSystemOfParameters R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem iso_square_inv {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem eqToIso_structureMap {X : Scheme.{u}} (s : BlowupSequence2 X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.modelOver hij)).hom ≫ s.structureMap2 j = s.structureMap2 i := by
  subst hij
  simp

private theorem level_iso_comp_structure_map {X : Scheme.{u}} {B B' : BlowupSequence2 X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.modelOver i ≅ B'.modelOver i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (hIndexLe9 : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.stepMap2 i = B.stepMap2 i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.structureMap2 i = B.structureMap2 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.stage_map_zero, B.stage_map_zero]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.stage_map_succ, B.stage_map_succ, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.stepMap2 n) ≫ B'.structureMap2 n
      = B.stepMap2 n ≫ B.structureMap2 n
    rw [hIndexLe9 n hn, Category.assoc, ih hn.le]

private theorem map_mem_support_of_mem_comap {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem inv_mem_support_comap {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact map_mem_support_of_mem_comap g.inv (I.comap g.hom) hx'

private theorem isIso_restrict_of_eq {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem isOpenMap_iso_hom {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem isSnc_pullback_iso_inv {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : hasSimpleNormalCrossings (preimageVanishingIdeal p S)) :
    hasSimpleNormalCrossings (preimageVanishingIdeal (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, hfJ, hIdealEq⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have hEstimate20 : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine regularParams_congr n (fun i => hEstimate20 (fs i)) ?_
    exact regularParams_ringEquiv
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) hfJ
  · have h1 : (preimageVanishingIdeal (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [preimageVanishingIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (preimageVanishingIdeal p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [preimageVanishingIdeal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, vanishingIdeal_preimage_affine_iso g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, hIdealEq,
      Ideal.map_span]
    simp [map_prod]

theorem BlowupSequence2.IsSequenceIso.symm {X : Scheme.{u}} {B B' : BlowupSequence2 X}
    (h : B.IsSequenceIso B') : B'.IsSequenceIso B := by
  obtain ⟨hL, e, h0, hIndexLe9, centerCompat4⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.stepMap2 i
        = B'.stepMap2 i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact iso_square_inv (e (i + 1) hi') (e i hi'.le) (B.stepMap2 i)
      (B'.stepMap2 i) (hIndexLe9 i hi')
  have hCenterComap5 : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← centerCompat4 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, hCenterComap5⟩

theorem BlowupSequence2.IsSequenceIso.trans {X : Scheme.{u}} {B B' B'' : BlowupSequence2 X}
    (h : B.IsSequenceIso B') (h' : B'.IsSequenceIso B'') : B.IsSequenceIso B'' := by
  obtain ⟨hL, e, h0, hIndexLe9, centerCompat4⟩ := h
  obtain ⟨hL', g, hStepAux5, exists_generator_or_raising_bracket, hTailSpec2⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, hStepAux5, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.stepMap2 i
        = B.stepMap2 i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, exists_generator_or_raising_bracket i hi', ← Category.assoc, hIndexLe9 i hi, Category.assoc]
  have hCenterComap5 : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, hTailSpec2 i hi', centerCompat4 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, hCenterComap5⟩

theorem BlowupSequence2.IsSequenceIso.exists_topIso {X : Scheme.{u}} {B B' : BlowupSequence2 X}
    (h : B.IsSequenceIso B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.finalMap = B.finalMap := by
  obtain ⟨hL, e, h0, hIndexLe9, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.modelOver hL), ?_⟩
  rw [BlowupSequence2.top_map_eq_stage_map_length, BlowupSequence2.top_map_eq_stage_map_length, Iso.trans_hom,
    Category.assoc, eqToIso_structureMap B' hL]
  exact level_iso_comp_structure_map e h0 hIndexLe9 B.length le_rfl

theorem IsResolutionSequence.of_equiv3 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : BlowupSequence2 X} (h : B.IsSequenceIso B') (hB : IsResolutionSequence k X f B) :
    IsResolutionSequence k X f B' := by
  obtain ⟨ε, hε⟩ := h.exists_topIso
  obtain ⟨hs, hp, hiso, hd, hc, hCenter2⟩ := hB
  have hMapEq12 : B'.finalMap = ε.inv ≫ B.finalMap := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hFirstProduct : AlgebraicGeometry.Smooth (B'.finalMap ≫ f) := by
    have := hs
    rw [hMapEq12, Category.assoc]
    infer_instance
  have hSecondProduct : AlgebraicGeometry.IsProper B'.finalMap := by
    have := hp
    rw [hMapEq12]
    infer_instance
  have hDeltaLe4 : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.finalMap f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.finalMap ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.finalMap ⁻¹ᵁ f.smoothLocus) ≫ B'.finalMap ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.finalMap) ∣_ f.smoothLocus) :=
        isIso_restrict_of_eq hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.finalMap ⁻¹ᵁ f.smoothLocus))
      (B'.finalMap ∣_ f.smoothLocus)
  have fourCoordinateTensor : Dense (⇑B'.finalMap ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.finalMap ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.finalMap ⁻¹' (f.smoothLocus : Set X)) := by
      rw [hMapEq12]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (isOpenMap_iso_hom ε.symm)
  have hWidthLe : B'.centersSupportedOver ((nonSmoothLocus f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, stageIso, h0, hIndexLe9, centerCompat4⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := inv_mem_support_comap (stageIso i hi'.le) (B'.center i) hx
    rw [centerCompat4 i hi'] at hy
    have hFromSpec := hc i hi' _ hy
    have hAux : (stageIso i hi'.le).hom ≫ B'.structureMap2 i = B.structureMap2 i :=
      level_iso_comp_structure_map stageIso h0 hIndexLe9 i hi'.le
    have hinv : (stageIso i hi'.le).inv ≫ B.structureMap2 i = B'.structureMap2 i := by
      rw [← hAux, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hVal2 : B'.structureMap2 i x = B.structureMap2 i ((stageIso i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [hVal2]
    exact hFromSpec
  have hDepthLe : hasSimpleNormalCrossings (preimageVanishingIdeal B'.finalMap (nonSmoothLocus f)) := by
    rw [hMapEq12]
    exact isSnc_pullback_iso_inv ε B.finalMap (nonSmoothLocus f) hCenter2
  exact ⟨hFirstProduct, hSecondProduct, hDeltaLe4, fourCoordinateTensor, hWidthLe, hDepthLe⟩

end SchemeGeometry

end
