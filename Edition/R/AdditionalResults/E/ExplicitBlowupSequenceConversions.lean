/- Reading edition
Builds functorial towers from successive blowup maps, converts ordinary and marked
sequences between explicit and functorial presentations, and constructs sequences of
length zero.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure BlowupSequenceData (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  stepSpec : ∀ i, i < length → isBlowup (map i) (center i)

namespace BlowupSequenceData

variable {X : Scheme.{u}}

def proj (d : BlowupSequenceData X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem proj_zero3 (d : BlowupSequenceData X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem proj_succ (d : BlowupSequenceData X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def iteratedMap (d : BlowupSequenceData X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ iteratedMap d i k

private def singleCoordHom (d : BlowupSequenceData X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ iteratedMap d i (j - i)

private theorem eqToHom_iteratedMap_of_zero (d : BlowupSequenceData X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ iteratedMap d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : iteratedMap d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem transitionMap_refl (d : BlowupSequenceData X) (i : ℕ) :
    singleCoordHom d (le_refl i) = 𝟙 (d.obj i) :=
  eqToHom_iteratedMap_of_zero d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem iteratedMap_zero (d : BlowupSequenceData X) (i : ℕ) :
    iteratedMap d i 0 = 𝟙 (d.obj i) := rfl

private theorem iteratedMap_succ (d : BlowupSequenceData X) (i k : ℕ) :
    iteratedMap d i (k + 1) = d.map (i + k) ≫ iteratedMap d i k := rfl

private theorem map_comp_eqToHom (d : BlowupSequenceData X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem iteratedMap_congr_length (d : BlowupSequenceData X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    iteratedMap d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ iteratedMap d i k' := by
  subst h
  simp

private theorem iteratedMap_congr_start (d : BlowupSequenceData X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    iteratedMap d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ iteratedMap d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem iteratedMap_comp (d : BlowupSequenceData X) (i a b : ℕ) :
    iteratedMap d (i + a) b ≫ iteratedMap d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ iteratedMap d i (a + b) := by
  induction b with
  | zero =>
      show iteratedMap d (i + a) 0 ≫ iteratedMap d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ iteratedMap d i a
      rw [iteratedMap_zero, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [iteratedMap_succ, Category.assoc, ih, ← Category.assoc,
        map_comp_eqToHom d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem transitionMap_eq_iteratedMap (d : BlowupSequenceData X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    singleCoordHom d h = eqToHom (congrArg d.obj hk) ≫ iteratedMap d i k := by
  subst hk
  unfold singleCoordHom
  rw [iteratedMap_congr_length d i (show i + k - i = k by omega)]
  simp

private theorem transitionMap_comp (d : BlowupSequenceData X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    singleCoordHom d hjl ≫ singleCoordHom d hij = singleCoordHom d (hij.trans hjl) := by
  rw [transitionMap_eq_iteratedMap d hjl (l - j) (by omega), transitionMap_eq_iteratedMap d hij (j - i) (by omega),
    transitionMap_eq_iteratedMap d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    iteratedMap_congr_start d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [iteratedMap_comp d i (j - i) (l - j)]
  simp

def expTower (d : BlowupSequenceData X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := singleCoordHom d (leOfHom f.unop)
  map_id n := transitionMap_refl d n.unop
  map_comp f g := (transitionMap_comp d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem tower_obj (d : BlowupSequenceData X) (i : ℕ) : d.expTower.obj (op i) = d.obj i := rfl

private theorem iteratedMap_one (d : BlowupSequenceData X) (i : ℕ) :
    iteratedMap d i 1 = d.map i := by
  show d.map (i + 0) ≫ iteratedMap d i 0 = d.map i
  exact Category.comp_id _

private theorem eqToHom_comp_iteratedMap (d : BlowupSequenceData X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ iteratedMap d i k' = iteratedMap d i k := by
  subst h
  simp

private theorem transitionMap_succ (d : BlowupSequenceData X) (i : ℕ) (h : i ≤ i + 1) :
    singleCoordHom d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := eqToHom_comp_iteratedMap d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold singleCoordHom
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact iteratedMap_one d i

@[simp]
theorem tower_map_succ (d : BlowupSequenceData X) (i : ℕ) :
    d.expTower.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  transitionMap_succ d i (Nat.le_succ i)

theorem tower_step_spec (d : BlowupSequenceData X) (i : ℕ) (hi : i < d.length) :
    isBlowup (d.expTower.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.stepSpec i hi
  rw [tower_map_succ]
  exact h

def toBlowupSequence (d : BlowupSequenceData X) : BlowupSequence2 X where
  length := d.length
  expTower := d.expTower
  isoZero := d.isoZero
  center := d.center
  stepSpec := fun i hi => tower_step_spec d i hi

@[simp]
theorem toBlowupSequence_length (d : BlowupSequenceData X) : d.toBlowupSequence.length = d.length := rfl

@[simp]
theorem toBlowupSequence_tower (d : BlowupSequenceData X) : d.toBlowupSequence.expTower = d.expTower := rfl

theorem toBlowupSequence_modelOver (d : BlowupSequenceData X) (i : ℕ) : d.toBlowupSequence.modelOver i = d.obj i := rfl

@[simp]
theorem toBlowupSequence_center (d : BlowupSequenceData X) (i : ℕ) : d.toBlowupSequence.center i = d.center i := rfl

@[simp]
theorem toBlowupSequence_isoZero (d : BlowupSequenceData X) : d.toBlowupSequence.isoZero = d.isoZero := rfl

@[simp]
theorem toBlowupSequence_stepMap (d : BlowupSequenceData X) (i : ℕ) : d.toBlowupSequence.stepMap2 i = d.map i :=
  tower_map_succ d i

@[simp]
theorem toBlowupSequence_proj (d : BlowupSequenceData X) (i : ℕ) : d.toBlowupSequence.structureMap2 i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.toBlowupSequence.dropUnit (Nat.zero_le 0) = 𝟙 (d.toBlowupSequence.modelOver 0) :=
        d.toBlowupSequence.expTower.map_id (op 0)
      have h1 : d.toBlowupSequence.structureMap2 0 = d.toBlowupSequence.dropUnit (Nat.zero_le 0) ≫ d.toBlowupSequence.isoZero.hom :=
        BlowupSequence2.stage_map_eq_transition_comp_iso d.toBlowupSequence 0
      have h2 : d.toBlowupSequence.structureMap2 0 = d.toBlowupSequence.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.toBlowupSequence.dropUnit (Nat.le_succ j) = d.map j :=
        (BlowupSequence2.transition_eq_tower_map d.toBlowupSequence (Nat.le_succ j)).trans (tower_map_succ d j)
      have h3 : d.toBlowupSequence.dropUnit (Nat.le_succ j) ≫ d.toBlowupSequence.structureMap2 j
          = d.toBlowupSequence.structureMap2 (j + 1) :=
        BlowupSequence2.transition_comp_structure_map d.toBlowupSequence (Nat.le_succ j)
      have h5 : d.toBlowupSequence.dropUnit (Nat.le_succ j) ≫ d.toBlowupSequence.structureMap2 j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def ofBlowupSequence (s : BlowupSequence2 X) : BlowupSequenceData X where
  length := s.length
  obj := s.modelOver
  map := s.stepMap2
  isoZero := s.isoZero
  center := s.center
  stepSpec := fun i hi => s.step_center_spec i hi

@[simp]
theorem ofBlowupSequence_length (s : BlowupSequence2 X) : (ofBlowupSequence s).length = s.length := rfl

@[simp]
theorem ofBlowupSequence_obj (s : BlowupSequence2 X) (i : ℕ) : (ofBlowupSequence s).obj i = s.modelOver i := rfl

@[simp]
theorem ofBlowupSequence_map (s : BlowupSequence2 X) (i : ℕ) : (ofBlowupSequence s).map i = s.stepMap2 i := rfl

@[simp]
theorem ofBlowupSequence_center (s : BlowupSequence2 X) (i : ℕ) : (ofBlowupSequence s).center i = s.center i := rfl

@[simp]
theorem ofBlowupSequence_isoZero (s : BlowupSequence2 X) : (ofBlowupSequence s).isoZero = s.isoZero := rfl

theorem ofBlowupSequence_proj (s : BlowupSequence2 X) (i : ℕ) : proj (ofBlowupSequence s) i = s.structureMap2 i := by
  induction i with
  | zero =>
    have h1 : s.expTower.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.expTower.obj (Opposite.op 0)) :=
      s.expTower.map_id (Opposite.op 0)
    have h2 : s.structureMap2 0 = s.isoZero.hom := by
      rw [BlowupSequence2.stage_map_eq_transition_comp_iso, BlowupSequence2.transition_eq_tower_map, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (ofBlowupSequence s).map i ≫ proj (ofBlowupSequence s) i = s.structureMap2 (i + 1)
    rw [ih]
    show s.stepMap2 i ≫ s.structureMap2 i = s.structureMap2 (i + 1)
    rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp_structure_map]

end BlowupSequenceData

def trivialData (X : Scheme.{u}) : BlowupSequenceData X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  stepSpec := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem trivialData_length (X : Scheme.{u}) : (trivialData X).length = 0 := rfl

@[simp]
theorem trivialData_obj (X : Scheme.{u}) (i : ℕ) : (trivialData X).obj i = X := rfl

@[simp]
theorem trivialData_map (X : Scheme.{u}) (i : ℕ) : (trivialData X).map i = 𝟙 X := rfl

@[simp]
theorem trivialData_center (X : Scheme.{u}) (i : ℕ) : (trivialData X).center i = ⊤ := rfl

@[simp]
theorem trivialData_isoZero (X : Scheme.{u}) :
    (trivialData X).isoZero = Iso.refl X := rfl

structure MarkedBlowupSequenceData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends BlowupSequenceData X where
  proj : ∀ i : ℕ, toBlowupSequenceData.obj i ⟶ X
  proj_zero : proj 0 = toBlowupSequenceData.isoZero.hom
  proj_succ : ∀ i : ℕ, proj (i + 1) = toBlowupSequenceData.map i ≫ proj i
  ideal : ∀ i : ℕ, (toBlowupSequenceData.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSequenceData.obj i).IdealSheafData
  boundary5 : ideal 0 = I.comap toBlowupSequenceData.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toBlowupSequenceData.isoZero.hom)
  stepValid : ∀ i, i < toBlowupSequenceData.length →
    ((toBlowupSequenceData.center i).support : Set ↥(toBlowupSequenceData.obj i)) ⊆ orderLocus (ideal i) m
  smooth_component_union_center : ∀ i, i < toBlowupSequenceData.length →
    AlgebraicGeometry.Smooth ((toBlowupSequenceData.center i).subschemeι ≫ proj i ≫ p)
  component_union_has_normal_crossings : ∀ i, i < toBlowupSequenceData.length →
    CenterHasNormalCrossings (proj i ≫ p) (toBlowupSequenceData.center i) (boundary i)
  idealStep : ∀ i, i < toBlowupSequenceData.length →
    exceptionalIdeal (toBlowupSequenceData.map i) (toBlowupSequenceData.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toBlowupSequenceData.map i)
  boundaryStep : ∀ i, i < toBlowupSequenceData.length →
    boundary (i + 1) =
      (boundary i).map (strictTransformIdeal (toBlowupSequenceData.map i) (toBlowupSequenceData.center i)) ++
        [exceptionalIdeal (toBlowupSequenceData.map i) (toBlowupSequenceData.center i)]

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_eq_recursive_proj (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.proj i = BlowupSequenceData.proj d.toBlowupSequenceData i := by
  induction i with
  | zero =>
      rw [BlowupSequenceData.proj_zero3]
      exact d.proj_zero
  | succ i ih =>
      rw [d.proj_succ i, BlowupSequenceData.proj_succ, ih]

theorem proj_eq_sequence_proj (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.proj i = d.toBlowupSequenceData.toBlowupSequence.structureMap2 i :=
  (d.proj_eq_recursive_proj i).trans (BlowupSequenceData.toBlowupSequence_proj d.toBlowupSequenceData i).symm

private theorem center_support_subset_orderLocus (d : MarkedBlowupSequenceData p I m E) (i : ℕ)
    (hi : i < d.toBlowupSequenceData.length) :
    ((d.toBlowupSequenceData.center i).support : Set ↥(d.toBlowupSequenceData.obj i)) ⊆
      orderLocus (d.ideal i) m :=
  d.stepValid i hi

private theorem smooth_center_over_sequence (d : MarkedBlowupSequenceData p I m E) (i : ℕ)
    (hi : i < d.toBlowupSequenceData.length) :
    AlgebraicGeometry.Smooth
      ((d.toBlowupSequenceData.center i).subschemeι ≫ d.toBlowupSequenceData.toBlowupSequence.structureMap2 i ≫ p) := by
  have h := d.smooth_component_union_center i hi
  rw [proj_eq_sequence_proj d i] at h
  exact h

private theorem center_normal_crossings_over_sequence (d : MarkedBlowupSequenceData p I m E) (i : ℕ)
    (hi : i < d.toBlowupSequenceData.length) :
    CenterHasNormalCrossings (d.toBlowupSequenceData.toBlowupSequence.structureMap2 i ≫ p) (d.toBlowupSequenceData.center i)
      (d.boundary i) := by
  have h := d.component_union_has_normal_crossings i hi
  rw [d.proj_eq_sequence_proj i] at h
  exact h

private theorem sequence_ideal_step (d : MarkedBlowupSequenceData p I m E) (i : ℕ)
    (hi : i < d.toBlowupSequenceData.length) :
    exceptionalIdeal (d.toBlowupSequenceData.toBlowupSequence.stepMap2 i)
          (show (d.toBlowupSequenceData.toBlowupSequence.modelOver i).IdealSheafData from d.toBlowupSequenceData.center i) ^ m *
        (show (d.toBlowupSequenceData.toBlowupSequence.modelOver (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toBlowupSequenceData.toBlowupSequence.modelOver i).IdealSheafData from d.ideal i).comap
        (d.toBlowupSequenceData.toBlowupSequence.stepMap2 i) := by
  have key := d.idealStep i hi
  have h : d.toBlowupSequenceData.toBlowupSequence.stepMap2 i = d.toBlowupSequenceData.map i :=
    BlowupSequenceData.toBlowupSequence_stepMap d.toBlowupSequenceData i
  rw [h]
  exact key

private theorem sequence_boundary_step (d : MarkedBlowupSequenceData p I m E) (i : ℕ)
    (hi : i < d.toBlowupSequenceData.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (strictTransformIdeal (d.toBlowupSequenceData.toBlowupSequence.stepMap2 i) (d.toBlowupSequenceData.center i)) ++
        [exceptionalIdeal (d.toBlowupSequenceData.toBlowupSequence.stepMap2 i) (d.toBlowupSequenceData.center i)] := by
  have key := d.boundaryStep i hi
  have h : d.toBlowupSequenceData.toBlowupSequence.stepMap2 i = d.toBlowupSequenceData.map i :=
    BlowupSequenceData.toBlowupSequence_stepMap d.toBlowupSequenceData i
  rw [h]
  exact key

def toPrincipalization2 (d : MarkedBlowupSequenceData p I m E) : MarkedBlowupSequence p I m E where
  toBlowupSequence2 := d.toBlowupSequenceData.toBlowupSequence
  ideal := d.ideal
  boundary := d.boundary
  boundary5 := d.boundary5
  boundary_zero := d.boundary_zero
  smooth_component_union_center := fun i hi => smooth_center_over_sequence d i hi
  component_union_has_normal_crossings := fun i hi => center_normal_crossings_over_sequence d i hi
  stepValid := fun i hi => center_support_subset_orderLocus d i hi
  idealStep := fun i hi => sequence_ideal_step d i hi
  boundaryStep := fun i hi => sequence_boundary_step d i hi

@[simp]
theorem toPrincipalization_tower (d : MarkedBlowupSequenceData p I m E) :
    d.toPrincipalization2.toBlowupSequence2 = d.toBlowupSequenceData.toBlowupSequence := rfl

@[simp]
theorem toPrincipalization_length (d : MarkedBlowupSequenceData p I m E) :
    d.toPrincipalization2.toBlowupSequence2.length = d.toBlowupSequenceData.length := rfl

theorem toPrincipalization_modelOver (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.toBlowupSequence2.modelOver i = d.toBlowupSequenceData.obj i := rfl

@[simp]
theorem toPrincipalization_ideal (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.ideal i = d.ideal i := rfl

@[simp]
theorem toPrincipalization_boundary (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.boundary i = d.boundary i := rfl

@[simp]
theorem toPrincipalization_center (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.toBlowupSequence2.center i = d.toBlowupSequenceData.center i := rfl

theorem toPrincipalization_stepMap (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.toBlowupSequence2.stepMap2 i = d.toBlowupSequenceData.map i :=
  BlowupSequenceData.toBlowupSequence_stepMap d.toBlowupSequenceData i

theorem toPrincipalization_proj (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.toBlowupSequence2.structureMap2 i = d.proj i :=
  (BlowupSequenceData.toBlowupSequence_proj d.toBlowupSequenceData i).trans (d.proj_eq_recursive_proj i).symm

@[simp]
theorem toPrincipalization_stageStructureMap (d : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    d.toPrincipalization2.stageStructureMap i = d.proj i ≫ p := by
  rw [MarkedBlowupSequence.stageStructureMap_eq, toPrincipalization_proj]
  rfl

@[simp]
theorem toPrincipalization_finalIdeal (d : MarkedBlowupSequenceData p I m E) :
    d.toPrincipalization2.finalIdeal = d.ideal d.toBlowupSequenceData.length := rfl

private theorem sequence_proj_zero (s : MarkedBlowupSequence p I m E) :
    s.toBlowupSequence2.structureMap2 0 = (BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2).isoZero.hom := by
  have h1 : s.toBlowupSequence2.expTower.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toBlowupSequence2.expTower.obj (Opposite.op 0)) :=
    s.toBlowupSequence2.expTower.map_id (Opposite.op 0)
  show s.toBlowupSequence2.structureMap2 0 = s.toBlowupSequence2.isoZero.hom
  rw [BlowupSequence2.stage_map_eq_transition_comp_iso, BlowupSequence2.transition_eq_tower_map, h1, Category.id_comp]

private theorem sequence_proj_succ (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    s.toBlowupSequence2.structureMap2 (i + 1) =
      (BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2).map i ≫ s.toBlowupSequence2.structureMap2 i := by
  show s.toBlowupSequence2.structureMap2 (i + 1)
      = s.toBlowupSequence2.stepMap2 i ≫ s.toBlowupSequence2.structureMap2 i
  rw [BlowupSequence2.step_eq_transition, BlowupSequence2.transition_comp_structure_map]

def ofMarkedSequence (s : MarkedBlowupSequence p I m E) : MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2
  proj := fun i => s.toBlowupSequence2.structureMap2 i
  proj_zero := sequence_proj_zero s
  proj_succ := fun i => sequence_proj_succ s i
  ideal := s.ideal
  boundary := s.boundary
  boundary5 := s.boundary5
  boundary_zero := s.boundary_zero
  stepValid := fun i hi => s.stepValid i hi
  smooth_component_union_center := fun i hi => s.smooth_component_union_center i hi
  component_union_has_normal_crossings := fun i hi => s.component_union_has_normal_crossings i hi
  idealStep := fun i hi => s.idealStep i hi
  boundaryStep := fun i hi => s.boundaryStep i hi

@[simp]
theorem ofMarkedSequence_toBlowupSequenceData (s : MarkedBlowupSequence p I m E) :
    (ofMarkedSequence s).toBlowupSequenceData = BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2 := rfl

@[simp]
theorem ofMarkedSequence_length (s : MarkedBlowupSequence p I m E) :
    (ofMarkedSequence s).toBlowupSequenceData.length = s.toBlowupSequence2.length := rfl

@[simp]
theorem ofMarkedSequence_proj (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (ofMarkedSequence s).proj i = s.toBlowupSequence2.structureMap2 i := rfl

@[simp]
theorem ofMarkedSequence_map (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (ofMarkedSequence s).toBlowupSequenceData.map i = s.toBlowupSequence2.stepMap2 i := rfl

@[simp]
theorem ofMarkedSequence_ideal (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (ofMarkedSequence s).ideal i = s.ideal i := rfl

@[simp]
theorem ofMarkedSequence_boundary (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (ofMarkedSequence s).boundary i = s.boundary i := rfl

@[simp]
theorem ofMarkedSequence_center (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    (ofMarkedSequence s).toBlowupSequenceData.center i = s.toBlowupSequence2.center i := rfl

end MarkedBlowupSequenceData

def trivialMarkedData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := trivialData X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  proj_succ := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  boundary5 := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  stepValid := fun i hi => absurd hi (Nat.not_lt_zero i)
  smooth_component_union_center := fun i hi => absurd hi (Nat.not_lt_zero i)
  component_union_has_normal_crossings := fun i hi => absurd hi (Nat.not_lt_zero i)
  idealStep := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundaryStep := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem trivialMarkedData_toBlowupSequenceData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivialMarkedData p I m E).toBlowupSequenceData = trivialData X := rfl

@[simp]
theorem trivialMarkedData_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivialMarkedData p I m E).toBlowupSequenceData.length = 0 := rfl

@[simp]
theorem trivialMarkedData_obj {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivialMarkedData p I m E).toBlowupSequenceData.obj i = X := rfl

@[simp]
theorem trivialMarkedData_center {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivialMarkedData p I m E).toBlowupSequenceData.center i = ⊤ := rfl

@[simp]
theorem trivialMarkedData_proj {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivialMarkedData p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem trivialMarkedData_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivialMarkedData p I m E).ideal i = I := rfl

@[simp]
theorem trivialMarkedData_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (trivialMarkedData p I m E).boundary i = E := rfl

@[simp]
theorem trivialMarkedData_sequence_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivialMarkedData p I m E).toPrincipalization2.toBlowupSequence2.length = 0 := rfl

end SchemeGeometry
