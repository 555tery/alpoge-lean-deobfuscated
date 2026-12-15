/- Reading edition
Defines pullbacks and boundary equivalence for marked ideals, then formulates
dimension-dependent conditions on tower centers, resolution, and compatibility with smooth
morphisms and field extensions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.C.CenterConditionCasesAndMonotonicity
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def kerSubschemeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem ker_subscheme_iso_hom_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem ker_subscheme_iso_inv_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (kerSubschemeIso f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← ker_subscheme_iso_hom_comp f, Iso.inv_hom_id_assoc]

namespace ResolutionProblem

def pullbackAlong (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structureMap2 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem pullback_along_base (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).base = T.base := rfl

@[simp] theorem pullback_along_scheme (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).scheme = Y := rfl

@[simp] theorem pullback_along_mult (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).mult = T.mult := rfl

theorem pullback_along_structure_map (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).structureMap2 = q := rfl

theorem pullback_along_ideal (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).ideal = T.ideal.comap h := rfl

theorem pullback_along_boundary (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def baseChange2 (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    ResolutionProblem.{u} where
  base := L
  scheme := pullback T.structureMap2 (fieldSpecMap T.base L f)
  structureMap2 := pullback.snd T.structureMap2 (fieldSpecMap T.base L f)
  ideal := T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))

@[simp] theorem base_change_base (T : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChange2 L f).base = L := rfl

@[simp] theorem base_change_mult (T : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.baseChange2 L f).mult = T.mult := rfl

theorem base_change_scheme (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).scheme = pullback T.structureMap2 (fieldSpecMap T.base L f) := rfl

theorem base_change_structure_map (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).structureMap2 = pullback.snd T.structureMap2 (fieldSpecMap T.base L f) := rfl

theorem base_change_ideal (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).ideal =
      T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := rfl

theorem base_change_boundary (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) := rfl

def subst (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structureMap2 := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem subst_base (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem subst_scheme (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem subst_mult (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem subst_structure_map (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).structureMap2 = q := rfl

theorem subst_ideal (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem subst_boundary (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def withBoundary (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  structureMap2 := T.structureMap2
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem with_boundary_base (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).base = T.base := rfl

@[simp] theorem with_boundary_scheme (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).scheme = T.scheme := rfl

@[simp] theorem with_boundary_structure_map (T : ResolutionProblem.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).structureMap2 = T.structureMap2 := rfl

@[simp] theorem with_boundary_ideal (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).ideal = T.ideal := rfl

@[simp] theorem with_boundary_mult (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).mult = T.mult := rfl

@[simp] theorem with_boundary_boundary (T : ResolutionProblem.{u})
    (E : List T.scheme.IdealSheafData) : (T.withBoundary E).boundary = E := rfl

@[simp] theorem with_boundary_dim (T : ResolutionProblem.{u}) (E : List T.scheme.IdealSheafData) :
    (T.withBoundary E).dim = T.dim := rfl

@[simp] theorem with_boundary_self (T : ResolutionProblem.{u}) :
    T.withBoundary T.boundary = T := rfl

def removeUnitIdeals {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def BoundaryEquiv {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  removeUnitIdeals E = removeUnitIdeals E'

theorem boundary_equiv_iff {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    BoundaryEquiv E E' ↔ removeUnitIdeals E = removeUnitIdeals E' := Iff.rfl

theorem BoundaryEquiv.refl2 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    BoundaryEquiv E E := rfl

theorem BoundaryEquiv.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : BoundaryEquiv E E') : BoundaryEquiv E' E := Eq.symm h

theorem BoundaryEquiv.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : BoundaryEquiv E E') (h' : BoundaryEquiv E' E'') : BoundaryEquiv E E'' := Eq.trans h h'

theorem remove_unit_ideals_append {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    removeUnitIdeals (A ++ B) = removeUnitIdeals A ++ removeUnitIdeals B := by
  simp [removeUnitIdeals, List.filter_append]

theorem BoundaryEquiv.list_append2 {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : BoundaryEquiv L₁ L₁') (h₂ : BoundaryEquiv L₂ L₂') :
    BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : removeUnitIdeals L₁ = removeUnitIdeals L₁' := h₁
  have e₂ : removeUnitIdeals L₂ = removeUnitIdeals L₂' := h₂
  show removeUnitIdeals (L₁ ++ L₂) = removeUnitIdeals (L₁' ++ L₂')
  rw [remove_unit_ideals_append, remove_unit_ideals_append, e₁, e₂]

private theorem remove_unit_ideals_map_filtered {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    removeUnitIdeals ((removeUnitIdeals L).map f) = removeUnitIdeals (L.map f) := by
  have hTopCase : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, removeUnitIdeals (a :: M) = removeUnitIdeals M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [removeUnitIdeals, hb]
  have hNeTopCase : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, removeUnitIdeals (a :: M) = a :: removeUnitIdeals M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [removeUnitIdeals, hb]
  induction L with
  | nil => simp [removeUnitIdeals]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have hfa2 : f a = ⊤ := by rw [ha]; exact hf
      rw [hTopCase ha L, List.map_cons, hTopCase hfa2 (L.map f), ih]
    · by_cases hfa2 : f a = ⊤
      · rw [hNeTopCase ha L, List.map_cons, List.map_cons,
          hTopCase hfa2 ((removeUnitIdeals L).map f), hTopCase hfa2 (L.map f), ih]
      · rw [hNeTopCase ha L, List.map_cons, List.map_cons,
          hNeTopCase hfa2 ((removeUnitIdeals L).map f), hNeTopCase hfa2 (L.map f), ih]

theorem BoundaryEquiv.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : BoundaryEquiv L L') :
    BoundaryEquiv (L.map f) (L'.map f) := by
  have e : removeUnitIdeals L = removeUnitIdeals L' := h
  show removeUnitIdeals (L.map f) = removeUnitIdeals (L'.map f)
  rw [← remove_unit_ideals_map_filtered f hf L, ← remove_unit_ideals_map_filtered f hf L', e]

def StandardUnderBoundaryEquiv : Prop :=
  ∀ (T : ResolutionProblem.{u}) (E' : List T.scheme.IdealSheafData), T.IsStandard →
    BoundaryEquiv T.boundary E' → (T.withBoundary E').IsStandard

def OrderBoundedByMult (T : ResolutionProblem.{u}) : Prop :=
  ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)

theorem order_bounded_by_mult_iff (T : ResolutionProblem.{u}) :
    T.OrderBoundedByMult ↔ ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def DifferentialPowerCondition (T : ResolutionProblem.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hft
  haveI : IsNoetherianRing T.base := inferInstance
  IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult

end ResolutionProblem

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundarySupport (s : MarkedBlowupSequence p I m E) (t : ℕ) : Set ↥(s.toBlowupSequence2.modelOver t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence2.modelOver t)))

theorem mem_boundary_support_iff (s : MarkedBlowupSequence p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSequence2.modelOver t)) :
    x ∈ s.boundarySupport t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toBlowupSequence2.modelOver t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence2.modelOver t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence2.modelOver t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem mem_boundary_support_iff_exists_index (s : MarkedBlowupSequence p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSequence2.modelOver t)) :
    x ∈ s.boundarySupport t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence2.modelOver t)) := by
  rw [mem_boundary_support_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def boundarySupportExcept (s : MarkedBlowupSequence p I m E) (j t : ℕ) :
    Set ↥(s.toBlowupSequence2.modelOver t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence2.modelOver t))

theorem mem_boundary_support_except_iff (s : MarkedBlowupSequence p I m E) (j t : ℕ)
    (x : ↥(s.toBlowupSequence2.modelOver t)) :
    x ∈ s.boundarySupportExcept j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence2.modelOver t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence2.modelOver t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence2.modelOver t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem boundary_support_except_subset (s : MarkedBlowupSequence p I m E) (j t : ℕ) :
    s.boundarySupportExcept j t ⊆ s.boundarySupport t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (mem_boundary_support_except_iff s j t x).mp hx
  exact (mem_boundary_support_iff_exists_index s t x).mpr ⟨i, hxi⟩

end MarkedBlowupSequence

structure TowerCompatibility (P : ℕ → Prop) (A B : ResolutionAlgorithm.{u}) : Prop where
  cert : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ i, i < (A T).toBlowupSequence2.length →
      CenterCondition ((A T).toBlowupSequence2.modelOver i) ((A T).stageStructureMap i) ((A T).ideal i) T.mult
        ((A T).boundarySupport i) ((A T).toBlowupSequence2.center i)
  valuationCompatibility : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    T.boundary = [] → T.OrderBoundedByMult →
    (A T).toBlowupSequence2.IsSequenceIso (B T).toBlowupSequence2
  base_change : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  fieldExtension : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  center_nonempty : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ i, i < (A T).toBlowupSequence2.length →
      (((A T).toBlowupSequence2.center i).support : Set ↥((A T).toBlowupSequence2.modelOver i)).Nonempty
  output_satisfies_requirement : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → (A T).isResolved
  smoothPullback : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      isPullbackAfterOmittingEmptyCenters h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  dimStep : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      IsSequencePullback h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  invariance : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    orderLocus T.ideal T.mult = ∅ → (A T).toBlowupSequence2.length = 0

theorem tower_compatibility_of_no_dimension (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : ResolutionAlgorithm.{u}) : TowerCompatibility P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem TowerCompatibility.mono {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : TowerCompatibility P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    TowerCompatibility Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.valuationCompatibility T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' hBoundaryEquiv hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' hBoundaryEquiv hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' hBoundaryEquiv hV' hQ'
    exact hs.fieldExtension T hV (hQP _ hQ) L f E' hBoundaryEquiv hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.output_satisfies_requirement T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' hBoundaryEquiv hV' hQ'
    exact hs.smoothPullback T hV (hQP _ hQ) Y q h hq E' hBoundaryEquiv hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' hBoundaryEquiv hV' hQ'
    exact hs.dimStep T hV (hQP _ hQ) Y q h hq E' hBoundaryEquiv hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.invariance T hV (hQP _ hQ)

theorem TowerCompatibility.smooth_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : TowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim) :
    isPullbackAfterOmittingEmptyCenters h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 :=
  hs.smoothPullback T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP'

theorem TowerCompatibility.surjective_smooth_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : TowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim) :
    IsSequencePullback h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.dimStep T hV hP Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP'

theorem TowerCompatibility.field_extension_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : TowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim) :
    isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.base_change T hV hP L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP'

theorem TowerCompatibility.field_extension_stagewise_pullback {P : ℕ → Prop}
    {A B : ResolutionAlgorithm.{u}} (hs : TowerCompatibility P A B) (T : ResolutionProblem.{u})
    (hV : T.IsStandard) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.fieldExtension T hV hP L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP'

structure ResolutionTowerSpec (P : ℕ → Prop) (A B : ResolutionAlgorithm.{u}) : Prop
    extends TowerCompatibility P A B where
  standardStep : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    orderLocus ((A T).ideal (A T).toBlowupSequence2.length) T.mult = ∅
  standardCompat2 : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim →
    ∀ t, t < (A T).toBlowupSequence2.length →
      ∃ J : ((A T).toBlowupSequence2.modelOver t).IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥((A T).toBlowupSequence2.modelOver t), x ∉ (A T).boundarySupport t →
          ∃ V : ((A T).toBlowupSequence2.modelOver t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        CenterCondition ((A T).toBlowupSequence2.modelOver t) ((A T).stageStructureMap t) J T.mult
          ((A T).boundarySupport t) ((A T).toBlowupSequence2.center t)

theorem resolution_spec_of_no_dimension (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : ResolutionAlgorithm.{u}) : ResolutionTowerSpec P A B :=
  ⟨tower_compatibility_of_no_dimension P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem ResolutionTowerSpec.mono {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : ResolutionTowerSpec P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    ResolutionTowerSpec Q A B :=
  ⟨hs.toTowerCompatibility.mono Q hQP,
    fun T hV hQ => hs.standardStep T hV (hQP _ hQ),
    fun T hV hQ => hs.standardCompat2 T hV (hQP _ hQ)⟩

structure BoundedOrderTowerCompatibility (P : ℕ → Prop) (A B : ResolutionAlgorithm.{u}) : Prop where
  cert : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ i, i < (A T).toBlowupSequence2.length →
      AuxiliaryCenterCondition ((A T).toBlowupSequence2.modelOver i) ((A T).stageStructureMap i) ((A T).ideal i) T.mult
        ((A T).boundarySupport i) ((A T).toBlowupSequence2.center i)
  base_change : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      ((T.baseChange2 L f).withBoundary E').OrderBoundedByMult →
      isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  fieldExtension : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      ((T.baseChange2 L f).withBoundary E').IsStandard →
      P ((T.baseChange2 L f).withBoundary E').dim →
      ((T.baseChange2 L f).withBoundary E').OrderBoundedByMult →
      IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  pushforward : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structureMap2 = q →
      IsSmoothEffectiveCartierDivisor T.structureMap2 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).IsStandard →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = pushforwardIdeal e J →
      IsSequencePushforward e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toBlowupSequence2
        (A T).toBlowupSequence2
  order_le : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ i, i ≤ (A T).toBlowupSequence2.length →
      ∀ x : ↥((A T).toBlowupSequence2.modelOver i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ i, i < (A T).toBlowupSequence2.length →
      (((A T).toBlowupSequence2.center i).support : Set ↥((A T).toBlowupSequence2.modelOver i)).Nonempty
  output_satisfies_requirement : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult → (A T).isResolved
  smoothPullback : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult →
      isPullbackAfterOmittingEmptyCenters h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  dimStep : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      ((T.pullbackAlong Y q h).withBoundary E').IsStandard →
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult →
      IsSequencePullback h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  invariance : ∀ T : ResolutionProblem.{u}, T.IsStandard → P T.dim → T.OrderBoundedByMult →
    orderLocus T.ideal T.mult = ∅ → (A T).toBlowupSequence2.length = 0

theorem bounded_order_compat_of_no_dimension (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : ResolutionAlgorithm.{u}) : BoundedOrderTowerCompatibility P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem BoundedOrderTowerCompatibility.mono {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundedOrderTowerCompatibility P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    BoundedOrderTowerCompatibility Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' hBoundaryEquiv hV' hQ' hOrderBound11
    exact hs.base_change T hV (hQP _ hQ) hO L f E' hBoundaryEquiv hV' (hQP _ hQ') hOrderBound11
  · intro T hV hQ hO L _ _ f E' hBoundaryEquiv hV' hQ' hOrderBound11
    exact hs.fieldExtension T hV (hQP _ hQ) hO L f E' hBoundaryEquiv hV' (hQP _ hQ') hOrderBound11
  · intro T hV hQ hO hb hm Y q e _ hq hs2 J hV' hdim hComapEq8
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq hs2 J hV' hdim hComapEq8
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.output_satisfies_requirement T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' hBoundaryEquiv hV' hQ' hOrderBound11
    exact hs.smoothPullback T hV (hQP _ hQ) hO Y q h hq E' hBoundaryEquiv hV' (hQP _ hQ') hOrderBound11
  · intro T hV hQ hO Y q h _ _ hq E' hBoundaryEquiv hV' hQ' hOrderBound11
    exact hs.dimStep T hV (hQP _ hQ) hO Y q h hq E' hBoundaryEquiv hV' (hQP _ hQ') hOrderBound11
  · intro T hV hQ hO
    exact hs.invariance T hV (hQP _ hQ) hO

theorem BoundedOrderTowerCompatibility.smooth_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundedOrderTowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (hO : T.OrderBoundedByMult) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim)
    (hOrderBound11 : (T.pullbackAlong Y q h).OrderBoundedByMult) :
    isPullbackAfterOmittingEmptyCenters h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.smoothPullback T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP' hOrderBound11

theorem BoundedOrderTowerCompatibility.surjective_smooth_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundedOrderTowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (hO : T.OrderBoundedByMult) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim)
    (hOrderBound11 : (T.pullbackAlong Y q h).OrderBoundedByMult) :
    IsSequencePullback h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.dimStep T hV hP hO Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP' hOrderBound11

theorem BoundedOrderTowerCompatibility.field_extension_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundedOrderTowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (hO : T.OrderBoundedByMult) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim)
    (hOrderBound11 : (T.baseChange2 L f).OrderBoundedByMult) :
    isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.base_change T hV hP hO L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP' hOrderBound11

theorem BoundedOrderTowerCompatibility.field_extension_stagewise_pullback {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundedOrderTowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (hO : T.OrderBoundedByMult) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim)
    (hOrderBound11 : (T.baseChange2 L f).OrderBoundedByMult) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.fieldExtension T hV hP hO L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) hV' hP' hOrderBound11

structure BoundaryPrefixCompatibility (P : ℕ → Prop) (j : ℕ) (A B : ResolutionAlgorithm.{u}) : Prop where
  base_change : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      E'.take (j + 1) = (T.baseChange2 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChange2 L f).withBoundary E').IsStandard,
      P ((T.baseChange2 L f).withBoundary E').dim →
      ((T.baseChange2 L f).withBoundary E').OrderBoundedByMult →
      ((T.baseChange2 L f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType →
      j < ((T.baseChange2 L f).withBoundary E').boundary.length →
      isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  fieldExtension : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.baseChange2 L f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E' →
      E'.take (j + 1) = (T.baseChange2 L f).boundary.take (j + 1) →
    ∀ hV' : ((T.baseChange2 L f).withBoundary E').IsStandard,
      P ((T.baseChange2 L f).withBoundary E').dim →
      ((T.baseChange2 L f).withBoundary E').OrderBoundedByMult →
      ((T.baseChange2 L f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType →
      j < ((T.baseChange2 L f).withBoundary E').boundary.length →
      IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
        (A ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2 (A T).toBlowupSequence2
  order_le : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i ≤ (A T).toBlowupSequence2.length →
      ∀ x : ↥((A T).toBlowupSequence2.modelOver i), orderAt ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ i, i < (A T).toBlowupSequence2.length →
      (((A T).toBlowupSequence2.center i).support : Set ↥((A T).toBlowupSequence2.modelOver i)).Nonempty
  pushforward : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).IsStandard →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      IsSequencePushforward (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toBlowupSequence2
        (A T).toBlowupSequence2
  shape : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toBlowupSequence2.modelOver t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toBlowupSequence2.length, IsSmoothEffectiveCartierDivisor ((A T).stageStructureMap t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toBlowupSequence2.isoZero.hom ∧
      (∀ t < (A T).toBlowupSequence2.length,
        (((A T).toBlowupSequence2.center t).support : Set ↥((A T).toBlowupSequence2.modelOver t)) ⊆
          (((D t).support : Set ↥((A T).toBlowupSequence2.modelOver t)))) ∧
      (b = true →
        0 < (A T).toBlowupSequence2.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toBlowupSequence2.center 0).support : Set ↥((A T).toBlowupSequence2.modelOver 0)))) ∧
        D 1 = (D 0).comap ((A T).toBlowupSequence2.stepMap2 0)) ∧
      (∀ t < (A T).toBlowupSequence2.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = strictTransformIdeal ((A T).toBlowupSequence2.stepMap2 t)
          ((A T).toBlowupSequence2.center t) (D t)) ∧
      (orderLocus (A T).finalIdeal T.mult ∩
        (((D (A T).toBlowupSequence2.length).support :
          Set ↥((A T).toBlowupSequence2.modelOver (A T).toBlowupSequence2.length)))) = ∅ ∧
      (∀ t < (A T).toBlowupSequence2.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          SupportContainsNoComponent J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).boundarySupportExcept j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          CenterCondition (D t).subscheme ((D t).subschemeι ≫ (A T).stageStructureMap t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).boundarySupportExcept j t)
            (((A T).toBlowupSequence2.center t).comap (D t).subschemeι))
  smoothPullback : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').IsStandard,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult →
      ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      isPullbackAfterOmittingEmptyCenters h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  dimStep : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim → T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structureMap2 = q →
    ∀ E' : List Y.IdealSheafData,
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
      E'.take (j + 1) = (T.pullbackAlong Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullbackAlong Y q h).withBoundary E').IsStandard,
      P ((T.pullbackAlong Y q h).withBoundary E').dim →
      ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult →
      ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType →
      j < ((T.pullbackAlong Y q h).withBoundary E').boundary.length →
      IsSequencePullback h (A ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
        (A T).toBlowupSequence2
  invariance : ∀ (T : ResolutionProblem.{u}) (hV : T.IsStandard), P T.dim →
    T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
    orderLocus T.ideal T.mult = ∅ → (A T).toBlowupSequence2.length = 0

theorem boundary_prefix_compat_of_no_dimension (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : ResolutionAlgorithm.{u}) : BoundaryPrefixCompatibility P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem BoundaryPrefixCompatibility.mono {P : ℕ → Prop} {j : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hs : BoundaryPrefixCompatibility P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    BoundaryPrefixCompatibility Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' hBoundaryEquiv hBoundaryPrime hV' hQ' hOrderBound11 hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' hBoundaryEquiv hBoundaryPrime hV' (hQP _ hQ') hOrderBound11 hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' hBoundaryEquiv hBoundaryPrime hV' hQ' hOrderBound11 hD' hj'
    exact hs.fieldExtension T hV (hQP _ hQ) hO hD hj L f E' hBoundaryEquiv hBoundaryPrime hV' (hQP _ hQ') hOrderBound11
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim hComapEq8
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim hComapEq8
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' hBoundaryEquiv hBoundaryPrime hV' hQ' hOrderBound11 hD' hj'
    exact hs.smoothPullback T hV (hQP _ hQ) hO hD hj Y q h hq E' hBoundaryEquiv hBoundaryPrime hV' (hQP _ hQ')
      hOrderBound11 hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' hBoundaryEquiv hBoundaryPrime hV' hQ' hOrderBound11 hD' hj'
    exact hs.dimStep T hV (hQP _ hQ) hO hD hj Y q h hq E' hBoundaryEquiv hBoundaryPrime hV'
      (hQP _ hQ') hOrderBound11 hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.invariance T hV (hQP _ hQ) hO hD hj hcs

theorem BoundaryPrefixCompatibility.smooth_pullback {P : ℕ → Prop} {j : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hs : BoundaryPrefixCompatibility P j A B) (T : ResolutionProblem.{u})
    (hV : T.IsStandard) (hP : P T.dim) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim)
    (hOrderBound11 : (T.pullbackAlong Y q h).OrderBoundedByMult)
    (hD' : (T.pullbackAlong Y q h).DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    isPullbackAfterOmittingEmptyCenters h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.smoothPullback T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) rfl hV' hP' hOrderBound11 hD' hj'

theorem BoundaryPrefixCompatibility.surjective_smooth_pullback {P : ℕ → Prop} {j : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hs : BoundaryPrefixCompatibility P j A B) (T : ResolutionProblem.{u})
    (hV : T.IsStandard) (hP : P T.dim) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structureMap2 = q)
    (hV' : (T.pullbackAlong Y q h).IsStandard) (hP' : P (T.pullbackAlong Y q h).dim)
    (hOrderBound11 : (T.pullbackAlong Y q h).OrderBoundedByMult)
    (hD' : (T.pullbackAlong Y q h).DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hj' : j < (T.pullbackAlong Y q h).boundary.length) :
    IsSequencePullback h (A (T.pullbackAlong Y q h)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.dimStep T hV hP hO hD hj Y q h hq (T.pullbackAlong Y q h).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) rfl hV' hP' hOrderBound11 hD' hj'

theorem BoundaryPrefixCompatibility.field_extension_pullback {P : ℕ → Prop} {j : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hs : BoundaryPrefixCompatibility P j A B) (T : ResolutionProblem.{u})
    (hV : T.IsStandard) (hP : P T.dim) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim)
    (hOrderBound11 : (T.baseChange2 L f).OrderBoundedByMult)
    (hD' : (T.baseChange2 L f).DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChange2 L f).boundary.length) :
    isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.base_change T hV hP hO hD hj L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) rfl hV' hP' hOrderBound11 hD' hj'

theorem BoundaryPrefixCompatibility.field_extension_stagewise_pullback {P : ℕ → Prop} {j : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hs : BoundaryPrefixCompatibility P j A B) (T : ResolutionProblem.{u})
    (hV : T.IsStandard) (hP : P T.dim) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.baseChange2 L f).IsStandard) (hP' : P (T.baseChange2 L f).dim)
    (hOrderBound11 : (T.baseChange2 L f).OrderBoundedByMult)
    (hD' : (T.baseChange2 L f).DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hj' : j < (T.baseChange2 L f).boundary.length) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (A (T.baseChange2 L f)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  exact hs.fieldExtension T hV hP hO hD hj L f (T.baseChange2 L f).boundary
    (ResolutionProblem.BoundaryEquiv.refl2 _) rfl hV' hP' hOrderBound11 hD' hj'

structure BoundaryIndexShiftCompatibility (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) : Prop where
  shift : ∀ (T : ResolutionProblem.{u}), P T.dim → T.OrderBoundedByMult →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2, T.DifferentialPowerCondition hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv E₁ E₁' → ResolutionProblem.BoundaryEquiv E₂ E₂' →
      (T.withBoundary (E₁ ++ D :: E₂)).IsStandard →
      (T.withBoundary (E₁' ++ D :: E₂')).IsStandard →
      ((A E₁.length) (T.withBoundary (E₁ ++ D :: E₂))).toBlowupSequence2.IsSequenceIso
        ((A E₁'.length) (T.withBoundary (E₁' ++ D :: E₂'))).toBlowupSequence2

theorem index_shift_compat_of_no_dimension (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → ResolutionAlgorithm.{u}) : BoundaryIndexShiftCompatibility P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem BoundaryIndexShiftCompatibility.mono {P : ℕ → Prop} {A : ℕ → ResolutionAlgorithm.{u}}
    (hs : BoundaryIndexShiftCompatibility P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    BoundaryIndexShiftCompatibility Q A := by
  refine ⟨?_⟩
  intro T hQAux hO hft hD E₁ E₂ E₁' E₂' D hBoundaryCompat2 hValidAux3 hV hV'
  exact hs.shift T (hQP _ hQAux) hO hft hD E₁ E₂ E₁' E₂' D hBoundaryCompat2 hValidAux3 hV hV'

def HasCenterCertificateOver (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), CenterCondition W q I m Mem Z

theorem has_center_certificate_over_iff (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    HasCenterCertificateOver k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), CenterCondition W q I m Mem Z := Iff.rfl

theorem has_center_certificate_of_cert {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : CenterCondition W q I m Mem Z) : HasCenterCertificateOver k W I m Mem Z :=
  ⟨q, h⟩

theorem center_cert_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    HasCenterCertificateOver k W I m Mem Z :=
  ⟨q, CenterCondition.basic2 h⟩

theorem center_cert_of_two_le_mult {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : HasCenterCertificateOver k W I m Mem Z :=
  ⟨q, CenterCondition.exists_cubic_dominant hm⟩

theorem center_cert_mono_memory {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem memSet : Set ↥W} {Z : W.IdealSheafData}
    (h : HasCenterCertificateOver k W I m Mem Z) (hsub : Mem ⊆ memSet) : HasCenterCertificateOver k W I m memSet Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, center_condition_mono hsub hq⟩

theorem TowerCompatibility.has_center_certificate_at_stage {P : ℕ → Prop} {A B : ResolutionAlgorithm.{u}}
    (hs : TowerCompatibility P A B) (T : ResolutionProblem.{u}) (hV : T.IsStandard) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toBlowupSequence2.length) :
    HasCenterCertificateOver T.base ((A T).toBlowupSequence2.modelOver t) ((A T).ideal t) T.mult
      ((A T).boundarySupport t) ((A T).toBlowupSequence2.center t) :=
  ⟨(A T).stageStructureMap t, hs.cert T hV hP t ht⟩

end SchemeGeometry
