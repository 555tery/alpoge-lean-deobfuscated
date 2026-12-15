/- Reading edition
Defines the concatenation of a blowup sequence with a second sequence starting at its
final scheme, computing objects, maps, centers and projections, and extends this to marked
sequences under isomorphism-invariance axioms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem isBlowup.of_eq2 {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : isBlowup π J) (hA : A = A') (hB : B = B') :
    isBlowup (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace BlowupSequenceData

variable {X : Scheme.{u}}

theorem proj_eq_of_inner_eq_on_subcone (d : BlowupSequenceData X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))

def appendObj (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem appendObj_of_le {i : ℕ} (h : i ≤ s.length) : appendObj s t i = s.obj i := if_pos h

theorem appendObj_of_gt {i : ℕ} (h : s.length < i) :
    appendObj s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem appendObj_zero : appendObj s t 0 = s.obj 0 := appendObj_of_le s t (Nat.zero_le _)

theorem appendObj_succ_of_lt {i : ℕ} (h : i < s.length) :
    appendObj s t (i + 1) = s.obj (i + 1) :=
  appendObj_of_le s t (by omega)

theorem appendObj_of_eq_length {i : ℕ} (h : i = s.length) : appendObj s t i = s.obj s.length := by
  subst h
  exact appendObj_of_le s t le_rfl

theorem appendObj_succ_of_eq_length {i : ℕ} (h : i = s.length) :
    appendObj s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [appendObj_of_gt s t (by omega), h2]

theorem appendObj_succ_of_gt {i : ℕ} (h : s.length < i) :
    appendObj s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [appendObj_of_gt s t (by omega), h2]

def appendMap (i : ℕ) : appendObj s t (i + 1) ⟶ appendObj s t i :=
  if h : i < s.length then
    eqToHom (appendObj_succ_of_lt s t h) ≫ s.map i ≫ eqToHom (appendObj_of_le s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (appendObj_succ_of_gt s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (appendObj_of_gt s t h2).symm
  else
    eqToHom (appendObj_succ_of_eq_length s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (appendObj_of_eq_length s t (by omega)).symm

def appendCenter (i : ℕ) : (appendObj s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (appendObj_of_le s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (appendObj_of_gt s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (appendObj_of_eq_length s t (by omega)))

theorem appendMap_isBlowup (i : ℕ) (hi : i < s.length + t.length) :
    isBlowup (appendMap s t i) (appendCenter s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have hStepEq13 : appendMap s t i =
        eqToHom (appendObj_succ_of_lt s t h) ≫ s.map i ≫
          eqToHom (appendObj_of_le s t (le_of_lt h)).symm := dif_pos h
    have hCenterEq4 : appendCenter s t i =
        (s.center i).comap (eqToHom (appendObj_of_le s t (le_of_lt h))) := dif_pos h
    rw [hStepEq13, hCenterEq4]
    exact isBlowup.of_eq2 (s.stepSpec i h) (appendObj_succ_of_lt s t h).symm
      (appendObj_of_le s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have hStepEq13 : appendMap s t s.length =
        eqToHom (appendObj_succ_of_eq_length s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (appendObj_of_eq_length s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have hCenterEq4 : appendCenter s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (appendObj_of_eq_length s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [hStepEq13, hCenterEq4, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact isBlowup.of_eq2 (isBlowup.comp_iso2 (t.stepSpec 0 ht) t.isoZero)
      (appendObj_succ_of_eq_length s t (rfl : s.length = s.length)).symm
      (appendObj_of_eq_length s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have hStepEq13 : appendMap s t i =
        eqToHom (appendObj_succ_of_gt s t h) ≫             t.map (i - s.length) ≫
          eqToHom (appendObj_of_gt s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have hCenterEq4 : appendCenter s t i =
        (t.center (i - s.length)).comap (eqToHom (appendObj_of_gt s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [hStepEq13, hCenterEq4]
    exact isBlowup.of_eq2 (t.stepSpec (i - s.length) hlt)
      (appendObj_succ_of_gt s t h).symm (appendObj_of_gt           s t h).symm

def append4 : BlowupSequenceData X where
  length := s.length + t.length
  obj := appendObj s t
  map := appendMap s t
  isoZero := eqToIso (appendObj_zero s t) ≪≫ s.isoZero
  center := appendCenter s t
  stepSpec := fun i hi => appendMap_isBlowup s t i hi

@[simp]
theorem append_length : (s.append4 t).length = s.length + t.length := rfl

theorem append_obj_of_le {i : ℕ} (h : i ≤ s.length) : (s.append4 t).obj i = s.obj i :=
  appendObj_of_le s t h

theorem append_obj_of_gt {i : ℕ} (h : s.length < i) :
    (s.append4 t).obj i = t.obj (i - s.length) :=
  appendObj_of_gt s t h

theorem append_obj_zero : (s.append4 t).obj 0 = s.obj 0 := appendObj_zero s t

theorem append_obj_succ_of_lt {i : ℕ} (h : i < s.length) :
    (s.append4 t).obj (i + 1) = s.obj (i + 1) :=
  appendObj_succ_of_lt s t h

theorem append_obj_succ_of_gt {i : ℕ} (h : s.length < i) :
    (s.append4 t).obj (i + 1) = t.obj (i - s.length + 1) :=
  appendObj_succ_of_gt s t h

theorem append_obj_length_succ : (s.append4 t).obj (s.length + 1) = t.obj 1 :=
  appendObj_succ_of_eq_length s t rfl

theorem append_obj_total_length (h : 0 < t.length) :
    (s.append4 t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show appendObj s t (s.length + t.length) = t.obj t.length
  rw [appendObj_of_gt s t (by omega), h2]

theorem append_isoZero_hom :
    (s.append4 t).isoZero.hom = eqToHom (append_obj_zero s t) ≫ s.isoZero.hom := rfl

theorem append_map_of_lt {i : ℕ} (h : i < s.length) :
    (s.append4 t).map i =
      eqToHom (append_obj_succ_of_lt s t h) ≫ s.map i ≫
        eqToHom (append_obj_of_le s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem append_map_of_gt {i : ℕ} (h : s.length < i) :
    (s.append4 t).map i =
      eqToHom (append_obj_succ_of_gt s t h) ≫ t.map (i - s.length) ≫
        eqToHom (append_obj_of_gt s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem append_map_at_length :
    (s.append4 t).map s.length =
      eqToHom (append_obj_length_succ s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (append_obj_of_le s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem append_center_of_lt {i : ℕ} (h : i < s.length) :
    (s.append4 t).center i = (s.center i).comap (eqToHom (append_obj_of_le s t (le_of_lt h))) := by
  exact dif_pos h

theorem append_center_of_gt {i : ℕ} (h : s.length < i) :
    (s.append4 t).center i =
      (t.center (i - s.length)).comap (eqToHom (append_obj_of_gt s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem append_center_at_length :
    (s.append4 t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (append_obj_of_le s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem proj_append_of_le {i : ℕ} (h : i ≤ s.length) :
    proj (s.append4 t) i = eqToHom (append_obj_of_le s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [proj_succ, ih (le_of_lt hn), append_map_of_lt s t hn, proj_succ]
    simp

private theorem map_eq_eqToHom_conj {Y : Scheme.{u}} (d : BlowupSequenceData Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem append_obj_eq_second_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.append4 b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_obj_of_gt a b hgt, hsub]

private theorem append_map_eq_second_succ {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.append4 b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.append4 b).obj i) :
    (a.append4 b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [append_map_of_gt a b hgt, map_eq_eqToHom_conj b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem append_proj_tail {Y : Scheme.{u}} (a : BlowupSequenceData Y)
    (b : BlowupSequenceData (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.append4 b).obj i = b.obj (j + 1)),
      proj (a.append4 b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [proj_succ (a.append4 b) a.length, append_map_at_length a b,
        proj_append_of_le a b le_rfl, proj_succ b 0, proj_zero3 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [proj_succ (a.append4 b) (a.length + n + 1),
        append_map_eq_second_succ a b (a.length + n + 1) n rfl
          (append_obj_eq_second_succ a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (append_obj_eq_second_succ a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (append_obj_eq_second_succ a b (a.length + n + 1) n rfl),
        proj_succ b (n + 1)]
      simp

theorem proj_append_of_gt {i : ℕ} (h : s.length < i) :
    proj (s.append4 t) i =
      eqToHom (append_obj_of_gt s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [proj_eq_of_inner_eq_on_subcone t hsub,
    append_proj_tail s t j (s.length + j + 1) rfl
      (append_obj_eq_second_succ s t (s.length + j + 1) j rfl)]
  simp

end BlowupSequenceData

structure IsoTransportAxioms : Prop where
  order_locus_comap_smooth : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    orderLocus (J.comap e.hom) n = ⇑e.hom.base ⁻¹' orderLocus J n
  center_normal_crossings_smooth_comap : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), CenterHasNormalCrossings q Z F →
      CenterHasNormalCrossings (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  isoInvariant : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  pullbackIsoCompat : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    strictTransformIdeal (π ≫ e.hom) Z D = strictTransformIdeal π (Z.comap e.hom) (D.comap e.hom)

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : MarkedBlowupSequenceData p I m E)
  (t : MarkedBlowupSequenceData (s.proj s.toBlowupSequenceData.length ≫ p) (s.ideal s.toBlowupSequenceData.length) m
    (s.boundary s.toBlowupSequenceData.length))

def appendedSequence : BlowupSequenceData X := s.toBlowupSequenceData.append4 t.toBlowupSequenceData

@[simp]
theorem appendedSequence_length :
    (s.appendedSequence t).length = s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := rfl

theorem appendedSequence_obj_of_le {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    (s.appendedSequence t).obj i = s.toBlowupSequenceData.obj i :=
  BlowupSequenceData.append_obj_of_le s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_obj_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendedSequence t).obj i = t.toBlowupSequenceData.obj (i - s.toBlowupSequenceData.length) :=
  BlowupSequenceData.append_obj_of_gt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_obj_zero : (s.appendedSequence t).obj 0 = s.toBlowupSequenceData.obj 0 :=
  BlowupSequenceData.append_obj_zero s.toBlowupSequenceData t.toBlowupSequenceData

theorem appendedSequence_obj_succ_of_lt {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendedSequence t).obj (i + 1) = s.toBlowupSequenceData.obj (i + 1) :=
  BlowupSequenceData.append_obj_succ_of_lt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_obj_succ_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendedSequence t).obj (i + 1) =
      t.toBlowupSequenceData.obj (i - s.toBlowupSequenceData.length + 1) :=
  BlowupSequenceData.append_obj_succ_of_gt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_obj_length_succ :
    (s.appendedSequence t).obj (s.toBlowupSequenceData.length + 1) = t.toBlowupSequenceData.obj 1 :=
  BlowupSequenceData.append_obj_length_succ s.toBlowupSequenceData t.toBlowupSequenceData

theorem appendedSequence_obj_total (h : 0 < t.toBlowupSequenceData.length) :
    (s.appendedSequence t).obj (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      t.toBlowupSequenceData.obj t.toBlowupSequenceData.length :=
  BlowupSequenceData.append_obj_total_length s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_isoZero_hom :
    (s.appendedSequence t).isoZero.hom =
      eqToHom (appendedSequence_obj_zero s t) ≫ s.toBlowupSequenceData.isoZero.hom := rfl

theorem appendedSequence_map_of_lt {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendedSequence t).map i =
      eqToHom (appendedSequence_obj_succ_of_lt s t h) ≫ s.toBlowupSequenceData.map i ≫
        eqToHom (appendedSequence_obj_of_le s t (le_of_lt h)).symm :=
  BlowupSequenceData.append_map_of_lt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_map_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendedSequence t).map i =
      eqToHom (appendedSequence_obj_succ_of_gt s t h) ≫
        t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length) ≫
        eqToHom (appendedSequence_obj_of_gt s t h).symm :=
  BlowupSequenceData.append_map_of_gt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_map_at_length :
    (s.appendedSequence t).map s.toBlowupSequenceData.length =
      eqToHom (appendedSequence_obj_length_succ s t) ≫ t.toBlowupSequenceData.map 0 ≫
        t.toBlowupSequenceData.isoZero.hom ≫
        eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length)).symm :=
  BlowupSequenceData.append_map_at_length s.toBlowupSequenceData t.toBlowupSequenceData

theorem appendedSequence_center_of_lt {i : ℕ} (h : i < s.toBlowupSequenceData.length) :
    (s.appendedSequence t).center i =
      (s.toBlowupSequenceData.center i).comap (eqToHom (appendedSequence_obj_of_le s t (le_of_lt h))) :=
  BlowupSequenceData.append_center_of_lt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_center_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.appendedSequence t).center i =
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length)).comap
        (eqToHom (appendedSequence_obj_of_gt s t h)) :=
  BlowupSequenceData.append_center_of_gt s.toBlowupSequenceData t.toBlowupSequenceData h

theorem appendedSequence_center_at_length :
    (s.appendedSequence t).center s.toBlowupSequenceData.length =
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv).comap
        (eqToHom (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))) :=
  BlowupSequenceData.append_center_at_length s.toBlowupSequenceData t.toBlowupSequenceData

def appendProj (i : ℕ) : (s.appendedSequence t).obj i ⟶ X :=
  if h : i ≤ s.toBlowupSequenceData.length then
    eqToHom (appendedSequence_obj_of_le s t h) ≫ s.proj i
  else
    eqToHom (appendedSequence_obj_of_gt s t (not_le.1 h)) ≫ t.proj (i - s.toBlowupSequenceData.length) ≫
      s.proj s.toBlowupSequenceData.length

theorem appendProj_of_le {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendProj t i = eqToHom (appendedSequence_obj_of_le s t h) ≫ s.proj i :=
  dif_pos h

theorem appendProj_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendProj t i =
      eqToHom (appendedSequence_obj_of_gt s t h) ≫ t.proj (i - s.toBlowupSequenceData.length) ≫
        s.proj s.toBlowupSequenceData.length :=
  dif_neg (not_le.2 h)

def appendIdeal (i : ℕ) : ((s.appendedSequence t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupSequenceData.length then
    (s.ideal i).comap (eqToHom (appendedSequence_obj_of_le s t h))
  else
    (t.ideal (i - s.toBlowupSequenceData.length)).comap (eqToHom (appendedSequence_obj_of_gt s t (not_le.1 h)))

theorem appendIdeal_of_le {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendIdeal t i = (s.ideal i).comap (eqToHom (appendedSequence_obj_of_le s t h)) :=
  dif_pos h

theorem appendIdeal_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendIdeal t i =
      (t.ideal (i - s.toBlowupSequenceData.length)).comap (eqToHom (appendedSequence_obj_of_gt s t h)) :=
  dif_neg (not_le.2 h)

private theorem comap_eqToHom_congr_index {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem appendIdeal_length_succ :
    s.appendIdeal t (s.toBlowupSequenceData.length + 1) =
      (t.ideal 1).comap (eqToHom (appendedSequence_obj_length_succ s t)) := by
  have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := Nat.lt_succ_self _
  refine (appendIdeal_of_gt s t hlt).trans ?_
  exact comap_eqToHom_congr_index (fun n => t.toBlowupSequenceData.obj n)
    (fun n => t.ideal n) (by omega) (appendedSequence_obj_of_gt s t hlt)
    (appendedSequence_obj_length_succ s t)

def appendBoundary (i : ℕ) : List ((s.appendedSequence t).obj i).IdealSheafData :=
  if h : i ≤ s.toBlowupSequenceData.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (appendedSequence_obj_of_le s t h)))
  else
    (t.boundary (i - s.toBlowupSequenceData.length)).map
      (fun D => D.comap (eqToHom (appendedSequence_obj_of_gt s t (not_le.1 h))))

theorem appendBoundary_of_le {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    s.appendBoundary t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (appendedSequence_obj_of_le s t h))) :=
  dif_pos h

theorem appendBoundary_of_gt {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    s.appendBoundary t i =
      (t.boundary (i - s.toBlowupSequenceData.length)).map
        (fun D => D.comap (eqToHom (appendedSequence_obj_of_gt s t h))) :=
  dif_neg (not_le.2 h)

private theorem map_comap_eqToHom_congr_index {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem appendBoundary_length_succ :
    s.appendBoundary t (s.toBlowupSequenceData.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (appendedSequence_obj_length_succ s t))) := by
  have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := Nat.lt_succ_self _
  refine (appendBoundary_of_gt s t hlt).trans ?_
  exact map_comap_eqToHom_congr_index
    (A := (s.appendedSequence t).obj (s.toBlowupSequenceData.length + 1))
    (F := fun n => t.toBlowupSequenceData.obj n) (fun n => t.boundary n)
    (s.toBlowupSequenceData.length + 1 - s.toBlowupSequenceData.length) 1 (by omega)
    (appendedSequence_obj_of_gt s t hlt) (appendedSequence_obj_length_succ s t)

theorem appendProj_zero : s.appendProj t 0 = (s.appendedSequence t).isoZero.hom := by
  rw [appendProj_of_le s t (Nat.zero_le _), appendedSequence_isoZero_hom, s.proj_zero]

private theorem proj_congr_index (d : MarkedBlowupSequenceData p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toBlowupSequenceData.obj h) ≫ d.proj j := by
  subst h
  simp

theorem appendProj_succ (i : ℕ) :
    s.appendProj t (i + 1) = (s.appendedSequence t).map i ≫ s.appendProj t i := by
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := by omega
    rw [appendProj_of_le s t h1, appendedSequence_map_of_lt s t             h, appendProj_of_le s t (le_of_lt h),
      s.proj_succ i]
    simp
  · subst h
    have hlt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + 1 := by omega
    have hsub : s.toBlowupSequenceData.length + 1 - s.toBlowupSequenceData.length = 1 := by omega
    have hp1 : t.proj 1 = t.toBlowupSequenceData.map 0 ≫ t.proj 0 := t.proj_succ 0
    rw [appendProj_of_gt s t hlt, appendedSequence_map_at_length s t,
      appendProj_of_le s t (le_refl s.toBlowupSequenceData.length),
      proj_congr_index t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toBlowupSequenceData.length < i + 1 := by omega
    have hsub : i + 1 - s.toBlowupSequenceData.length = (i - s.toBlowupSequenceData.length) + 1 := by omega
    have hp1 : t.proj (i - s.toBlowupSequenceData.length + 1) =
        t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length) ≫ t.proj (i - s.toBlowupSequenceData.length) :=
      t.proj_succ _
    rw [appendProj_of_gt s t h1, appendedSequence_map_of_gt s t             h, appendProj_of_gt s t h,
      proj_congr_index t hsub, hp1]
    simp

theorem appendIdeal_zero : s.appendIdeal t 0 = I.comap (s.appendedSequence t).isoZero.hom := by
  rw [appendIdeal_of_le s t (Nat.zero_le _), s.boundary5, appendedSequence_isoZero_hom]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem map_comap_comp_eqToHom {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem appendBoundary_zero :
    s.appendBoundary t 0 = E.map (fun D => D.comap (s.appendedSequence t).isoZero.hom) := by
  rw [appendBoundary_of_le s t (Nat.zero_le _), appendedSequence_isoZero_hom, s.boundary_zero]
  exact map_comap_comp_eqToHom (appendedSequence_obj_of_le s t (Nat.zero_le _))
    s.toBlowupSequenceData.isoZero.hom E

theorem append_center_subset_orderLocus (hinv : IsoTransportAxioms.{u}) (i : ℕ)
    (hi : i < (s.appendedSequence t).length) :
    (((s.appendedSequence t).center i).support : Set ↥((s.appendedSequence t).obj i)) ⊆
      orderLocus (s.appendIdeal t i) m := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ orderLocus K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ orderLocus (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have hIsoIdeals : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ orderLocus (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ orderLocus K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : orderLocus ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' orderLocus (K.comap e.hom) m :=
      hinv.order_locus_comap_smooth e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendedSequence_center_of_lt s t h, appendIdeal_of_le s t (le_of_lt h)]
    exact key _ _ (appendedSequence_obj_of_le s t (le_of_lt h)) (s.toBlowupSequenceData.center i) (s.ideal i)
      (s.stepValid i h)
  · subst h
    have hLenPos2 : 0 < t.toBlowupSequenceData.length := by omega
    have hb := t.stepValid 0 hLenPos2
    rw [t.boundary5] at hb
    have hbase := hIsoIdeals _ _ t.toBlowupSequenceData.isoZero (t.toBlowupSequenceData.center 0)
      (s.ideal s.toBlowupSequenceData.length) hb
    rw [appendedSequence_center_at_length s t,
      appendIdeal_of_le s t (le_refl s.toBlowupSequenceData.length)]
    exact key _ _ (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.ideal s.toBlowupSequenceData.length) hbase
  · have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    rw [appendedSequence_center_of_gt s t h, appendIdeal_of_gt s t h]
    exact key _ _ (appendedSequence_obj_of_gt s t h)
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length))
      (t.stepValid (i - s.toBlowupSequenceData.length) hsub)

private theorem append_center_smooth (hinv : IsoTransportAxioms.{u}) (i : ℕ)
    (hi : i < (s.appendedSequence t).length) :
    AlgebraicGeometry.Smooth
      (((s.appendedSequence t).center i).subschemeι ≫ s.appendProj t i ≫ p) := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendProj_of_le s t (le_of_lt h), appendedSequence_center_of_lt s t h]
    have hA := hinv.isoInvariant (s.proj i ≫ p)
      (eqToIso (appendedSequence_obj_of_le s t (le_of_lt h))) (s.toBlowupSequenceData.center i)
      (s.smooth_component_union_center i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have hLenPos2 : 0 < t.toBlowupSequenceData.length := by omega
    have hZeroStep := t.smooth_component_union_center 0 hLenPos2
    rw [t.proj_zero] at hZeroStep
    have hT := hinv.isoInvariant
      (t.toBlowupSequenceData.isoZero.hom ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      t.toBlowupSequenceData.isoZero.symm (t.toBlowupSequenceData.center 0) hZeroStep
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [appendProj_of_le s t (le_refl s.toBlowupSequenceData.length), appendedSequence_center_at_length s t]
    have hB := hinv.isoInvariant (s.proj s.toBlowupSequenceData.length ≫ p)
      (eqToIso (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length)))
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [appendProj_of_gt s t h, appendedSequence_center_of_gt s t h]
    have hC := hinv.isoInvariant
      (t.proj (i - s.toBlowupSequenceData.length) ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      (eqToIso (appendedSequence_obj_of_gt s t h))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.smooth_component_union_center (i - s.toBlowupSequenceData.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem comap_hom_comap_inv2 {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem map_comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, comap_hom_comap_inv2]

private theorem normal_crossings_eqToHom {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (hDataZ : CenterHasNormalCrossings q Z F) :
    CenterHasNormalCrossings (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using hDataZ

private theorem normal_crossings_of_iso {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : IsoTransportAxioms.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    CenterHasNormalCrossings q (Z.comap e.inv) F := by
  have h2 := hinv.center_normal_crossings_smooth_comap (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) hDataZ
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, map_comap_hom_inv e F] at h2
  exact h2

private theorem append_center_normal_crossings (hinv : IsoTransportAxioms.{u}) (i : ℕ)
    (hi : i < (s.appendedSequence t).length) :
    CenterHasNormalCrossings (s.appendProj t i ≫ p) ((s.appendedSequence t).center i)
      (s.appendBoundary t i) := by
  have hlen : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · rw [appendProj_of_le s t (le_of_lt h), appendedSequence_center_of_lt s t h,
      appendBoundary_of_le s t (le_of_lt h)]
    simp only [Category.assoc]
    exact normal_crossings_eqToHom (appendedSequence_obj_of_le s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toBlowupSequenceData.center i) (s.boundary i) (s.component_union_has_normal_crossings i h)
  · subst h
    have ht : 0 < t.toBlowupSequenceData.length := by omega
    have H0 := t.component_union_has_normal_crossings 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := normal_crossings_of_iso hinv t.toBlowupSequenceData.isoZero
      (s.proj s.toBlowupSequenceData.length ≫ p) (t.toBlowupSequenceData.center 0)
      (s.boundary s.toBlowupSequenceData.length) H0
    rw [appendProj_of_le s t (le_refl s.toBlowupSequenceData.length), appendedSequence_center_at_length s t,
      appendBoundary_of_le s t (le_refl s.toBlowupSequenceData.length)]
    simp only [Category.assoc]
    exact normal_crossings_eqToHom
      (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))
      (s.proj s.toBlowupSequenceData.length ≫ p)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.boundary s.toBlowupSequenceData.length) H1
  · have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    rw [appendProj_of_gt s t h, appendedSequence_center_of_gt s t h, appendBoundary_of_gt                      s t h]
    simp only [Category.assoc]
    exact normal_crossings_eqToHom (appendedSequence_obj_of_gt s t h)
      (t.proj (i - s.toBlowupSequenceData.length) ≫ s.proj s.toBlowupSequenceData.length ≫ p)
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length))
      (t.component_union_has_normal_crossings (i - s.toBlowupSequenceData.length) hsub)

private theorem comap_inv_comap_hom2 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem exceptional_factor_eqToHom {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : exceptionalIdeal g Z ^ n * J' = J.comap g) :
    exceptionalIdeal (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem append_ideal_step (algorithm : IsoTransportAxioms.{u}) (i : ℕ)
    (hi : i < (s.appendedSequence t).length) :
    exceptionalIdeal ((s.appendedSequence t).map i) ((s.appendedSequence t).center i) ^ m *
        s.appendIdeal t (i + 1) =
      (s.appendIdeal t i).comap ((s.appendedSequence t).map i) := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := h
    rw [appendedSequence_map_of_lt s t h, appendedSequence_center_of_lt s t h, appendIdeal_of_le s t h1,
      appendIdeal_of_le s t (le_of_lt h)]
    exact exceptional_factor_eqToHom (appendedSequence_obj_succ_of_lt s t h)
      (appendedSequence_obj_of_le s t (le_of_lt h)) (s.toBlowupSequenceData.map i) (s.toBlowupSequenceData.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.idealStep i h)
  · subst h
    have hLenPos2 : 0 < t.toBlowupSequenceData.length := by omega
    have hExcZero : exceptionalIdeal (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
        ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toBlowupSequenceData.length).comap
          (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom) := by
      rw [exceptional_ideal_eq_comap,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        comap_inv_comap_hom2 t.toBlowupSequenceData.isoZero (t.toBlowupSequenceData.center 0),
        ← t.boundary5]
      simpa only [exceptional_ideal_eq_comap, zero_add] using t.idealStep 0 hLenPos2
    rw [appendedSequence_map_at_length s t, appendedSequence_center_at_length s t,
      appendIdeal_length_succ s t, appendIdeal_of_le s t (le_refl s.toBlowupSequenceData.length),
      ← Category.assoc (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero.hom]
    exact exceptional_factor_eqToHom (appendedSequence_obj_length_succ s t)
      (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.ideal s.toBlowupSequenceData.length) (t.ideal 1) m hExcZero
  · have h1 : s.toBlowupSequenceData.length < i + 1 := by omega
    have hsub : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    have hidx : s.appendIdeal t (i + 1) =
        (t.ideal (i - s.toBlowupSequenceData.length + 1)).comap
          (eqToHom (appendedSequence_obj_succ_of_gt s t h))             := by
      rw [appendIdeal_of_gt s t h1]
      exact comap_eqToHom_congr_index (fun n => t.toBlowupSequenceData.obj   n)
        (fun n => t.ideal n) (by omega) (appendedSequence_obj_of_gt s t h1)
        (appendedSequence_obj_succ_of_gt s t h)
    rw [appendedSequence_map_of_gt s t h, appendedSequence_center_of_gt                  s t h, hidx, appendIdeal_of_gt s t h]
    exact exceptional_factor_eqToHom (appendedSequence_obj_succ_of_gt                      s t h)
      (appendedSequence_obj_of_gt s t h)
      (t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length))
      (t.ideal (i - s.toBlowupSequenceData.length + 1)) m
      (t.idealStep (i - s.toBlowupSequenceData.length) hsub)

private theorem boundary_update_eqToHom {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (boundaryTarget2 : List B'.IdealSheafData) (boundaryList : List A'.IdealSheafData)
    (hL : boundaryList = boundaryTarget2.map (strictTransformIdeal f Z) ++ [exceptionalIdeal f Z]) :
    boundaryList.map (fun D => D.comap (eqToHom hA)) =
      (boundaryTarget2.map (fun D => D.comap (eqToHom hB))).map
          (strictTransformIdeal (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [exceptionalIdeal (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem boundary_update_iso (hinv : IsoTransportAxioms.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (boundaryTarget2 : List C.IdealSheafData)
    (boundaryList : List A.IdealSheafData)
    (hBoundaryEq4 : boundaryList = (boundaryTarget2.map (fun D => D.comap e.hom)).map (strictTransformIdeal f Z) ++
      [exceptionalIdeal f Z]) :
    boundaryList = boundaryTarget2.map (strictTransformIdeal (f ≫ e.hom) (Z.comap e.inv)) ++
      [exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv)] := by
  have hDataZ : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have hStrictComap : (strictTransformIdeal f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      strictTransformIdeal (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show strictTransformIdeal f Z (D.comap e.hom) =
      strictTransformIdeal (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.pullbackIsoCompat f e (Z.comap e.inv) D, hDataZ]
  have hExcIsoInv : exceptionalIdeal (f ≫ e.hom) (Z.comap e.inv) = exceptionalIdeal f Z := by
    rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hDataZ]
  rw [hBoundaryEq4, List.map_map, hStrictComap, hExcIsoInv]

private theorem append_boundary_step (hinv : IsoTransportAxioms.{u}) (i : ℕ)
    (hi : i < (s.appendedSequence t).length) :
    s.appendBoundary t (i + 1) =
      (s.appendBoundary t i).map
          (strictTransformIdeal ((s.appendedSequence t).map i) ((s.appendedSequence t).center i)) ++
        [exceptionalIdeal ((s.appendedSequence t).map i) ((s.appendedSequence t).center i)] := by
  have hi' : i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := hi
  rcases lt_trichotomy i s.toBlowupSequenceData.length with h | h | h
  · have h1 : i + 1 ≤ s.toBlowupSequenceData.length := by omega
    rw [appendBoundary_of_le s t h1, appendBoundary_of_le                 s t (le_of_lt h),
      appendedSequence_map_of_lt s t h, appendedSequence_center_of_lt                    s t h]
    exact boundary_update_eqToHom (appendedSequence_obj_succ_of_lt                      s t h)
      (appendedSequence_obj_of_le s t (le_of_lt h)) (s.toBlowupSequenceData.map i) (s.toBlowupSequenceData.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.boundaryStep i h)
  · subst h
    have hLenPos2 : 0 < t.toBlowupSequenceData.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (strictTransformIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)) ++
          [exceptionalIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)] :=
      t.boundaryStep 0 hLenPos2
    have hBoundaryEq4 : t.boundary 1 =
        ((s.boundary s.toBlowupSequenceData.length).map
            (fun D => D.comap t.toBlowupSequenceData.isoZero.hom)).map
            (strictTransformIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)) ++
          [exceptionalIdeal (t.toBlowupSequenceData.map 0) (t.toBlowupSequenceData.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := boundary_update_iso hinv (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero
      (t.toBlowupSequenceData.center 0) (s.boundary s.toBlowupSequenceData.length) (t.boundary 1) hBoundaryEq4
    rw [appendBoundary_length_succ s t,
      appendBoundary_of_le s t (le_refl s.toBlowupSequenceData.length),
      appendedSequence_map_at_length s t, appendedSequence_center_at_length s t,
      ← Category.assoc (t.toBlowupSequenceData.map 0) t.toBlowupSequenceData.isoZero.hom]
    exact boundary_update_eqToHom (appendedSequence_obj_length_succ s t)
      (appendedSequence_obj_of_le s t (le_refl s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.map 0 ≫ t.toBlowupSequenceData.isoZero.hom)
      ((t.toBlowupSequenceData.center 0).comap t.toBlowupSequenceData.isoZero.inv)
      (s.boundary s.toBlowupSequenceData.length) (t.boundary 1) hb1
  · have hlt : i - s.toBlowupSequenceData.length < t.toBlowupSequenceData.length := by omega
    have hsucc : s.toBlowupSequenceData.length < i + 1 := by omega
    have hidx : i + 1 - s.toBlowupSequenceData.length = i - s.toBlowupSequenceData.length + 1 := by omega
    rw [appendBoundary_of_gt s t hsucc, appendBoundary_of_gt s t h,
      appendedSequence_map_of_gt s t h, appendedSequence_center_of_gt s t h,
      map_comap_eqToHom_congr_index (A := (s.appendedSequence t).obj (i + 1))
        (F := t.toBlowupSequenceData.obj) t.boundary
        (i + 1 - s.toBlowupSequenceData.length) (i - s.toBlowupSequenceData.length + 1) hidx
        (appendedSequence_obj_of_gt s t hsucc) (appendedSequence_obj_succ_of_gt s t h)]
    exact boundary_update_eqToHom (appendedSequence_obj_succ_of_gt s                                      t h)
      (appendedSequence_obj_of_gt s t h) (t.toBlowupSequenceData.map (i - s.toBlowupSequenceData.length))
      (t.toBlowupSequenceData.center (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length))
      (t.boundary (i - s.toBlowupSequenceData.length + 1))
      (t.boundaryStep (i - s.toBlowupSequenceData.length) hlt)

def append4 (hinv : IsoTransportAxioms.{u}) : MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := s.appendedSequence t
  proj := s.appendProj t
  proj_zero := appendProj_zero s t
  proj_succ := appendProj_succ s t
  ideal := s.appendIdeal t
  boundary := s.appendBoundary t
  boundary5 := appendIdeal_zero s t
  boundary_zero := appendBoundary_zero s t
  stepValid := fun i hi => append_center_subset_orderLocus s t hinv i hi
  smooth_component_union_center := fun i hi => append_center_smooth s t hinv i hi
  component_union_has_normal_crossings := fun i hi => append_center_normal_crossings s t hinv i hi
  idealStep := fun i hi => append_ideal_step s t hinv i hi
  boundaryStep := fun i hi => append_boundary_step s t hinv i hi

@[simp]
theorem append_toBlowupSequenceData (hinv : IsoTransportAxioms.{u}) :
    (s.append4 t hinv).toBlowupSequenceData = s.appendedSequence t := rfl

@[simp]
theorem append_length (hinv : IsoTransportAxioms.{u}) :
    (s.append4 t hinv).toBlowupSequenceData.length =
      s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := rfl

@[simp]
theorem append_principalization_length (hinv : IsoTransportAxioms.{u}) :
    (s.append4 t hinv).toPrincipalization2.toBlowupSequence2.length =
      s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := rfl

theorem append_proj (hinv : IsoTransportAxioms.{u}) (i : ℕ) :
    (s.append4 t hinv).proj i = s.appendProj t i := rfl

theorem append_ideal (hinv : IsoTransportAxioms.{u}) (i : ℕ) :
    (s.append4 t hinv).ideal i = s.appendIdeal t i := rfl

theorem append_boundary (hinv : IsoTransportAxioms.{u}) (i : ℕ) :
    (s.append4 t hinv).boundary i = s.appendBoundary t i := rfl

theorem append_obj_of_le (hinv : IsoTransportAxioms.{u}) {i : ℕ} (h : i ≤ s.toBlowupSequenceData.length) :
    (s.append4 t hinv).toBlowupSequenceData.obj i = s.toBlowupSequenceData.obj i :=
  appendedSequence_obj_of_le s t h

theorem append_obj_of_gt (hinv : IsoTransportAxioms.{u}) {i : ℕ} (h : s.toBlowupSequenceData.length < i) :
    (s.append4 t hinv).toBlowupSequenceData.obj i =
      t.toBlowupSequenceData.obj (i - s.toBlowupSequenceData.length) :=
  appendedSequence_obj_of_gt s t h

theorem append_obj_total_length (hinv : IsoTransportAxioms.{u}) (h : 0 < t.toBlowupSequenceData.length) :
    (s.append4 t hinv).toBlowupSequenceData.obj
        (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      t.toBlowupSequenceData.obj t.toBlowupSequenceData.length :=
  appendedSequence_obj_total s t h

theorem append_ideal_at_end (hinv : IsoTransportAxioms.{u}) (h : 0 < t.toBlowupSequenceData.length) :
    (s.append4 t hinv).ideal (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      (t.ideal t.toBlowupSequenceData.length).comap (eqToHom (appendedSequence_obj_total s t h)) := by
  have hgt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := by omega
  have key : s.appendIdeal t (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      (t.ideal t.toBlowupSequenceData.length).comap (eqToHom (appendedSequence_obj_total s t h)) := by
    rw [appendIdeal_of_gt s t hgt]
    exact comap_eqToHom_congr_index (fun n => t.toBlowupSequenceData.obj n)
      (fun n => t.ideal n) (by omega) (appendedSequence_obj_of_gt s t hgt)
      (appendedSequence_obj_total s t h)
  exact key

theorem append_boundary_at_end (hinv : IsoTransportAxioms.{u}) (h : 0 < t.toBlowupSequenceData.length) :
    (s.append4 t hinv).boundary (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      (t.boundary t.toBlowupSequenceData.length).map
        (fun D => D.comap (eqToHom (appendedSequence_obj_total s t h))) := by
  have hgt : s.toBlowupSequenceData.length < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length := by omega
  show s.appendBoundary t (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length) =
      (t.boundary t.toBlowupSequenceData.length).map
        (fun D => D.comap (eqToHom (appendedSequence_obj_total s t h)))
  refine (appendBoundary_of_gt s t hgt).trans ?_
  exact map_comap_eqToHom_congr_index
    (A := (s.appendedSequence t).obj (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length))
    (F := fun n => t.toBlowupSequenceData.obj n) (fun n => t.boundary n)
    (s.toBlowupSequenceData.length + t.toBlowupSequenceData.length - s.toBlowupSequenceData.length)
    t.toBlowupSequenceData.length (by omega)
    (appendedSequence_obj_of_gt s t hgt) (appendedSequence_obj_total s t h)

end MarkedBlowupSequenceData

end SchemeGeometry

end
