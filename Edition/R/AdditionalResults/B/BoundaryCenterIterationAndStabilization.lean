/- Reading edition
Describes each admissible boundary blowup, identifies the sequence length with the
stabilization index, and recovers its objects, ideals, boundaries and centers from
successive iterates.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundaryCenterBlowup (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  singleBlowupMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (terminalBoundaryCenter s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_length (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).length = 1 :=
  singleBlowupMarked_length h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_obj_zero (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).obj 0 = s.obj s.length :=
  singleBlowupMarked_obj_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_obj_succ (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) (i : ℕ) :
    (boundaryCenterBlowup s h).obj (i + 1) = exists_tangent_cone (terminalBoundaryCenter s) :=
  singleBlowupMarked_obj_succ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem boundary_center_blowup_center_zero (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).center 0 = terminalBoundaryCenter s :=
  singleBlowupMarked_center_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_map_zero (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).map 0 = exists_tangent_cone.proj (terminalBoundaryCenter s) :=
  singleBlowupMarked_map_zero h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_proj_one (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).proj 1 = exists_tangent_cone.proj (terminalBoundaryCenter s) :=
  singleBlowupMarked_proj_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_ideal_one (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).ideal 1 =
      frobeniusRootMatrix ((s.ideal s.length).comap (exists_tangent_cone.proj (terminalBoundaryCenter s)))
        ((terminalBoundaryCenter s).comap (exists_tangent_cone.proj (terminalBoundaryCenter s))) m :=
  singleBlowupMarked_ideal_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem boundary_center_blowup_boundary_one (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).boundary 1 =
      List.map (strictTransformIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s))
          (s.boundary s.length) ++
        [exceptionalIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s)] :=
  singleBlowupMarked_boundary_one h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem boundary_center_blowup_iso_zero_hom (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).isoZero.hom = eqToHom (boundary_center_blowup_obj_zero s h) := by
  rfl

theorem boundary_center_blowup_iso_zero_inv (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) :
    (boundaryCenterBlowup s h).isoZero.inv = eqToHom (boundary_center_blowup_obj_zero s h).symm :=
  rfl

theorem boundary_center_step_eq_append (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    boundaryCenterStep hinv s = s.append4 (boundaryCenterBlowup s h) hinv := by
  unfold boundaryCenterStep boundaryCenterBlowup
  rw [dif_pos h]

theorem boundary_center_step_length_of_adm (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    (boundaryCenterStep hinv s).length = s.length + 1 := by
  rw [boundary_center_step_eq_append hinv s h, append_length, boundary_center_blowup_length]

theorem length_stable_iff_not_admissible (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) (n : ℕ) :
    BoundaryCenterLengthStable hinv s n ↔ ¬ BoundaryCenterAdmissible (iterateBoundaryCenterStep hinv s n) := by
  constructor
  · intro h hMarked
    have hl := boundary_center_step_length_of_adm hinv (iterateBoundaryCenterStep hinv s n) hMarked
    have h' : (boundaryCenterStep hinv (iterateBoundaryCenterStep hinv s n)).length
        = (iterateBoundaryCenterStep hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (boundaryCenterStep hinv (iterateBoundaryCenterStep hinv s n)).length
        = (iterateBoundaryCenterStep hinv s n).length
    unfold boundaryCenterStep
    rw [dif_neg h]

theorem boundary_center_step_obj_succ (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    (boundaryCenterStep hinv s).obj (s.length + 1) = exists_tangent_cone (terminalBoundaryCenter s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [boundary_center_step_eq_append hinv s h, append_obj_of_gt s (boundaryCenterBlowup s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, boundary_center_blowup_obj_succ s h 0]

theorem boundary_center_step_ideal_succ (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    (boundaryCenterStep hinv s).ideal (s.length + 1) =
      (frobeniusRootMatrix ((s.ideal s.length).comap (exists_tangent_cone.proj (terminalBoundaryCenter s)))
          ((terminalBoundaryCenter s).comap (exists_tangent_cone.proj (terminalBoundaryCenter s))) m).comap
        (eqToHom (boundary_center_step_obj_succ hinv s h)) := by
  have key : ∀ d : MarkedBlowupSequenceData p I m E, d = s.append4 (boundaryCenterBlowup s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = exists_tangent_cone (terminalBoundaryCenter s),
        d.ideal (s.length + 1) =
          (frobeniusRootMatrix ((s.ideal s.length).comap (exists_tangent_cone.proj (terminalBoundaryCenter s)))
              ((terminalBoundaryCenter s).comap (exists_tangent_cone.proj (terminalBoundaryCenter s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [append_ideal, appendIdeal_length_succ, boundary_center_blowup_ideal_one]
    rfl
  exact key (boundaryCenterStep hinv s) (boundary_center_step_eq_append hinv s h)
    (boundary_center_step_obj_succ hinv s h)

private theorem append_center_blowup_boundary_succ (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (h : BoundaryCenterAdmissible s) (d : MarkedBlowupSequenceData p I m E)
    (hd : d = s.append4 (boundaryCenterBlowup s h) hinv)
    (e : d.obj (s.length + 1) = exists_tangent_cone (terminalBoundaryCenter s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (strictTransformIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s))
            (s.boundary s.length) ++
          [exceptionalIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s)]) := by
  subst hd
  refine Eq.trans (append_boundary s (boundaryCenterBlowup s h) hinv (s.length + 1)) ?_
  refine Eq.trans (appendBoundary_length_succ s (boundaryCenterBlowup s h)) ?_
  exact congrArg
    (List.map (fun D : (exists_tangent_cone (terminalBoundaryCenter s)).IdealSheafData => D.comap (eqToHom e)))
    (boundary_center_blowup_boundary_one s h)

theorem boundary_center_step_boundary_succ (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    (boundaryCenterStep hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (boundary_center_step_obj_succ hinv s h)))
        (List.map (strictTransformIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s))
            (s.boundary s.length) ++
          [exceptionalIdeal (exists_tangent_cone.proj (terminalBoundaryCenter s)) (terminalBoundaryCenter s)]) :=
  append_center_blowup_boundary_succ hinv s h (boundaryCenterStep hinv s)
    (boundary_center_step_eq_append hinv s h) (boundary_center_step_obj_succ hinv s h)

private theorem append_proj_of_length_lt (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.appendedSequence t).obj i = t.obj j) :
    s.appendProj t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact appendProj_of_gt s t hi

theorem boundary_center_step_proj_succ (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) :
    (boundaryCenterStep hinv s).proj (s.length + 1) =
      eqToHom (boundary_center_step_obj_succ hinv s h) ≫ exists_tangent_cone.proj (terminalBoundaryCenter s) ≫ s.proj s.length := by
  have key : ∀ d : MarkedBlowupSequenceData p I m E, d = s.append4 (boundaryCenterBlowup s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = exists_tangent_cone (terminalBoundaryCenter s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ exists_tangent_cone.proj (terminalBoundaryCenter s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [append_proj,
      append_proj_of_length_lt s (boundaryCenterBlowup s h) (s.length + 1) 1 (by omega) (by omega)
        (appendedSequence_obj_length_succ s (boundaryCenterBlowup s h)),
      boundary_center_blowup_proj_one]
    rfl
  exact key (boundaryCenterStep hinv s) (boundary_center_step_eq_append hinv s h)
    (boundary_center_step_obj_succ hinv s h)

end MarkedBlowupSequenceData

section Sequence2

variable {k : Type u} [Field k] {X : Scheme.{u}}

def boundaryCenterStopIndex (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n}

theorem stable_at_boundary_center_stop_index (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n) :
    MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) (boundaryCenterStopIndex hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem admissible_before_stop_index (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < boundaryCenterStopIndex hinv p I m E) :
    MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) := by
  have hn' : n < sInf {j : ℕ | MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) j} := hn
  have hTermination : ¬ MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra hMarked
  exact hTermination
    ((MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv (trivialMarkedData p I m E) n).mpr hMarked)

theorem stop_index_eq_of_first_stable (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (hTermination : MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n)
    (hMarked : ∀ j < n, MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) j)) :
    boundaryCenterStopIndex hinv p I m E = n := by
  have hNonzero : ∃ j : ℕ, MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) j := ⟨n, hTermination⟩
  have h1 : boundaryCenterStopIndex hinv p I m E ≤ n := Nat.sInf_le hTermination
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E)
      (boundaryCenterStopIndex hinv p I m E) := Nat.sInf_mem hNonzero
  exact ((MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv _ _).mp hmem) (hMarked _ hlt)

theorem boundary_center_sequence_eq_iterate (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    boundaryCenterSequence hinv p I m E =
      MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E)
        (boundaryCenterStopIndex hinv p I m E) :=
  rfl

private theorem iterate_length_of_admissible {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (n : ℕ) :
    (∀ j < n, MarkedBlowupSequenceData.BoundaryCenterAdmissible (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j)) →
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [MarkedBlowupSequenceData.iterate_boundary_center_step_zero, Nat.add_zero]
  | succ n ih =>
      intro hMarked
      have h2 : MarkedBlowupSequenceData.BoundaryCenterAdmissible (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s n) :=
        hMarked n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => hMarked j (Nat.lt_succ_of_lt hj))
      have e1 : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s (n + 1)).length
          = (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s n).length + 1 := by
        rw [MarkedBlowupSequenceData.iterate_boundary_center_step_succ,
          MarkedBlowupSequenceData.boundary_center_step_length_of_adm hinv _ h2]
      omega

theorem boundary_center_sequence_length (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (boundaryCenterSequence hinv p I m E).length = boundaryCenterStopIndex hinv p I m E := by
  have h := iterate_length_of_admissible hinv (trivialMarkedData p I m E)
    (boundaryCenterStopIndex hinv p I m E)
    (fun j hj => admissible_before_stop_index hinv p I m E j hj)
  rw [boundary_center_sequence_eq_iterate, h, trivialMarkedData_length, Nat.zero_add]

private theorem boundary_center_step_obj_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (MarkedBlowupSequenceData.boundaryCenterStep hinv d).obj i = d.obj i := by
  by_cases h : MarkedBlowupSequenceData.BoundaryCenterAdmissible d
  · rw [MarkedBlowupSequenceData.boundary_center_step_eq_append hinv d h]
    exact MarkedBlowupSequenceData.append_obj_of_le d (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hinv hi
  · have hs : MarkedBlowupSequenceData.boundaryCenterStep hinv d = d := by
      unfold MarkedBlowupSequenceData.boundaryCenterStep
      rw [dif_neg h]
    rw [hs]

private theorem length_le_boundary_center_step {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) :
    d.length ≤ (MarkedBlowupSequenceData.boundaryCenterStep hinv d).length := by
  by_cases h : MarkedBlowupSequenceData.BoundaryCenterAdmissible d
  · rw [MarkedBlowupSequenceData.boundary_center_step_length_of_adm hinv d h]
    omega
  · have hs : MarkedBlowupSequenceData.boundaryCenterStep hinv d = d := by
      unfold MarkedBlowupSequenceData.boundaryCenterStep
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem iterate_length_le_and_obj_eq {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (j : ℕ) :
    d.length ≤ (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).length ∧
      ∀ i ≤ d.length, (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [MarkedBlowupSequenceData.iterate_boundary_center_step_zero])
      · intro i _
        rw [MarkedBlowupSequenceData.iterate_boundary_center_step_zero]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [MarkedBlowupSequenceData.iterate_boundary_center_step_succ]
        exact length_le_boundary_center_step hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j)
      · intro i hi
        rw [MarkedBlowupSequenceData.iterate_boundary_center_step_succ,
          boundary_center_step_obj_of_le hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem iterate_boundary_center_step_add {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (a b : ℕ) :
    MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d (a + b) =
      MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, MarkedBlowupSequenceData.iterate_boundary_center_step_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, MarkedBlowupSequenceData.iterate_boundary_center_step_succ,
        MarkedBlowupSequenceData.iterate_boundary_center_step_succ, ih]

theorem boundary_center_sequence_obj (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ boundaryCenterStopIndex hinv p I m E) :
    (boundaryCenterSequence hinv p I m E).obj n =
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).obj
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length := by
  have hlen : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length = n := by
    have h := iterate_length_of_admissible hinv (trivialMarkedData p I m E) n
      (fun j hj => admissible_before_stop_index hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [trivialMarkedData_length, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : boundaryCenterStopIndex hinv p I m E = n + (boundaryCenterStopIndex hinv p I m E - n) := by
    omega
  rw [boundary_center_sequence_eq_iterate, hsplit, iterate_boundary_center_step_add hinv (trivialMarkedData p I m E) n
    (boundaryCenterStopIndex hinv p I m E - n)]
  exact (iterate_length_le_and_obj_eq hinv
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)
    (boundaryCenterStopIndex hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem comap_eqToHom_symm_cancel {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem iterate_prefix_succ {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) (j : ℕ) :
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j).IsPrefix
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s (j + 1)) := by
  by_cases h : MarkedBlowupSequenceData.BoundaryCenterAdmissible (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j)
  · rw [MarkedBlowupSequenceData.iterate_boundary_center_step_succ,
      MarkedBlowupSequenceData.boundary_center_step_eq_append hinv _ h]
    exact MarkedBlowupSequenceData.is_prefix_append _ _ hinv
  · have hs : MarkedBlowupSequenceData.boundaryCenterStep hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j)
        = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j := by
      unfold MarkedBlowupSequenceData.boundaryCenterStep
      rw [dif_neg h]
    rw [MarkedBlowupSequenceData.iterate_boundary_center_step_succ, hs]
    exact MarkedBlowupSequenceData.IsPrefix.refl2 _

private theorem iterate_prefix_of_le {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) {i j : ℕ} (hij : i ≤ j) :
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s i).IsPrefix
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact MarkedBlowupSequenceData.IsPrefix.refl2 _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact MarkedBlowupSequenceData.IsPrefix.refl2 _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (iterate_prefix_succ hinv s n)

private theorem ideal_eq_comap_of_prefix {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : MarkedBlowupSequenceData p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.IsPrefix B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (comap_eqToHom_symm_cancel (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem boundary_center_sequence_ideal (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ boundaryCenterStopIndex hinv p I m E) :
    (boundaryCenterSequence hinv p I m E).ideal n =
      ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).ideal
          (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length).comap
        (eqToHom (boundary_center_sequence_obj hinv p I m E n hn)) := by
  have hMarked : ∀ j < n, MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) j) :=
    fun j hj => admissible_before_stop_index hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length = n := by
    rw [iterate_length_of_admissible hinv (trivialMarkedData p I m E) n hMarked,
      trivialMarkedData_length, Nat.zero_add]
  have hpre : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).IsPrefix
      (boundaryCenterSequence hinv p I m E) := by
    rw [boundary_center_sequence_eq_iterate]
    exact iterate_prefix_of_le hinv (trivialMarkedData p I m E) hn
  exact ideal_eq_comap_of_prefix
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)
    (boundaryCenterSequence hinv p I m E) n hlen hpre (boundary_center_sequence_obj hinv p I m E n hn)

private theorem comap_eqToHom_self {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem map_comap_eqToHom_self {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eqToHom_self]

private theorem comap_comp_eqToHom {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eqToHom_self]

private theorem map_comap_comp_eqToHom {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, comap_comp_eqToHom hAB hBC hAC]

private theorem step_boundary_of_le_of_admissible (hinv : IsoTransportAxioms.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (MarkedBlowupSequenceData.boundaryCenterStep hinv s).obj i = s.obj i) :
    (MarkedBlowupSequenceData.boundaryCenterStep hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : MarkedBlowupSequenceData p I m E,
      d = s.append4 (MarkedBlowupSequenceData.boundaryCenterBlowup s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (MarkedBlowupSequenceData.append_boundary s (MarkedBlowupSequenceData.boundaryCenterBlowup s h) hinv i) ?_
    exact MarkedBlowupSequenceData.appendBoundary_of_le s (MarkedBlowupSequenceData.boundaryCenterBlowup s h) hi
  exact key (MarkedBlowupSequenceData.boundaryCenterStep hinv s)
    (MarkedBlowupSequenceData.boundary_center_step_eq_append hinv s h) ho

private theorem iterate_boundary_of_le_of_admissible (hinv : IsoTransportAxioms.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, MarkedBlowupSequenceData.BoundaryCenterAdmissible (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s j)) →
      ∀ ho : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).obj i = s.obj i,
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (map_comap_eqToHom_self ho (s.boundary i)).symm
  | succ d ih =>
      intro hMarked ho
      have h2 : MarkedBlowupSequenceData.BoundaryCenterAdmissible (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d) :=
        hMarked d (Nat.lt_succ_self d)
      have hlen : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).length = s.length + d :=
        iterate_length_of_admissible hinv s d (fun j hj => hMarked j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).length := by omega
      have hReversedObj : (MarkedBlowupSequenceData.boundaryCenterStep hinv
            (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d)).obj i
          = (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).obj i :=
        boundary_center_step_obj_of_le hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d) i hi'
      have hPrefixObj : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d).obj i = s.obj i :=
        Eq.trans hReversedObj.symm ho
      have hStep := step_boundary_of_le_of_admissible hinv
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv s d) h2 i hi' hReversedObj
      have hIh := ih (fun j hj => hMarked j (Nat.lt_succ_of_lt hj)) hPrefixObj
      exact Eq.trans hStep
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom hReversedObj))) hIh)
          (map_comap_comp_eqToHom hReversedObj hPrefixObj ho (s.boundary i)))

private theorem boundary_transport_of_index_eq
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : MarkedBlowupSequenceData p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem boundary_center_sequence_boundary (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ boundaryCenterStopIndex hinv p I m E) :
    (boundaryCenterSequence hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (boundary_center_sequence_obj hinv p I m E n hn)))
        ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).boundary
          (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length) := by
  have hPrefixSteps : ∀ j < n, MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) j) :=
    fun j hj => admissible_before_stop_index hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length = n := by
    rw [iterate_length_of_admissible hinv (trivialMarkedData p I m E) n hPrefixSteps,
      trivialMarkedData_length, Nat.zero_add]
  have h1 : n + (boundaryCenterStopIndex hinv p I m E - n) = boundaryCenterStopIndex hinv p I m E := by omega
  have hseq : boundaryCenterSequence hinv p I m E =
      MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)
        (boundaryCenterStopIndex hinv p I m E - n) := by
    have h2 : MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E)
        (n + (boundaryCenterStopIndex hinv p I m E - n))
        = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
            (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)
            (boundaryCenterStopIndex hinv p I m E - n) :=
      iterate_boundary_center_step_add hinv (trivialMarkedData p I m E) n (boundaryCenterStopIndex hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (boundary_center_sequence_eq_iterate hinv p I m E) h2
  have hSuffixSteps : ∀ j < boundaryCenterStopIndex hinv p I m E - n, MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) j) := by
    intro j hj
    have h3 : MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
        (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) j
        = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) (n + j) :=
      (iterate_boundary_center_step_add hinv (trivialMarkedData p I m E) n j).symm
    rw [h3]
    exact admissible_before_stop_index hinv p I m E (n + j) (by omega)
  have key : ∀ d : MarkedBlowupSequenceData p I m E,
      d = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
            (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)
            (boundaryCenterStopIndex hinv p I m E - n) →
      ∀ ho : d.obj n = (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).boundary n) := by
    rintro d rfl ho
    exact iterate_boundary_of_le_of_admissible hinv
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) n (by omega)
      (boundaryCenterStopIndex hinv p I m E - n) hSuffixSteps ho
  exact boundary_transport_of_index_eq (boundaryCenterSequence hinv p I m E)
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) n
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length hlen
    (key (boundaryCenterSequence hinv p I m E) hseq) (boundary_center_sequence_obj hinv p I m E n hn)

private theorem append_center_eq_appended_center {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u}) (i : ℕ) :
    (s.append4 t hinv).center i = (s.appendedSequence t).center i :=
  rfl

private theorem boundary_center_step_center_of_lt {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i < d.length)
    (e : (MarkedBlowupSequenceData.boundaryCenterStep hinv d).obj i = d.obj i) :
    (MarkedBlowupSequenceData.boundaryCenterStep hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : MarkedBlowupSequenceData.BoundaryCenterAdmissible d
  · have key : ∀ D : MarkedBlowupSequenceData p I m E,
        D = d.append4 (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hinv →
        ∀ hObjEq2 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom hObjEq2) := by
      rintro D rfl hObjEq2
      refine Eq.trans
        (append_center_eq_appended_center d (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hinv i) ?_
      exact MarkedBlowupSequenceData.appendedSequence_center_of_lt d (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hi
    exact key (MarkedBlowupSequenceData.boundaryCenterStep hinv d)
      (MarkedBlowupSequenceData.boundary_center_step_eq_append hinv d h) e
  · have hs : MarkedBlowupSequenceData.boundaryCenterStep hinv d = d := by
      unfold MarkedBlowupSequenceData.boundaryCenterStep
      rw [dif_neg h]
    have key : ∀ D : MarkedBlowupSequenceData p I m E, D = d →
        ∀ hObjEq2 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom hObjEq2) := by
      rintro D rfl hObjEq2
      exact (comap_eqToHom_self hObjEq2 _).symm
    exact key (MarkedBlowupSequenceData.boundaryCenterStep hinv d) hs e

private theorem iterate_center_of_lt_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).obj i = d.obj i,
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eqToHom_self e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).obj i = d.obj i :=
        (iterate_length_le_and_obj_eq hinv d j).2 i (le_of_lt hi)
      have hij : i < (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).length :=
        lt_of_lt_of_le hi (iterate_length_le_and_obj_eq hinv d j).1
      have e1 : (MarkedBlowupSequenceData.boundaryCenterStep hinv
            (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j)).obj i
          = (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j).obj i :=
        boundary_center_step_obj_of_le hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (boundary_center_step_center_of_lt hinv (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_comp_eqToHom e1 e2 e (d.center i)

private theorem step_center_at_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible d) (i : ℕ) (hi : i = d.length)
    (e : (MarkedBlowupSequenceData.boundaryCenterStep hinv d).obj i = d.obj d.length) :
    (MarkedBlowupSequenceData.boundaryCenterStep hinv d).center i =
      (MarkedBlowupSequenceData.terminalBoundaryCenter d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : MarkedBlowupSequenceData p I m E,
      D = d.append4 (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hinv →
      ∀ hObjEq2 : D.obj d.length = d.obj d.length,
        D.center d.length = (MarkedBlowupSequenceData.terminalBoundaryCenter d).comap (eqToHom hObjEq2) := by
    rintro D rfl hObjEq2
    have hc : (d.appendedSequence (MarkedBlowupSequenceData.boundaryCenterBlowup d h)).obj d.length
        = d.obj d.length :=
      MarkedBlowupSequenceData.appendedSequence_obj_of_le d (MarkedBlowupSequenceData.boundaryCenterBlowup d h) (le_refl d.length)
    have hObjEq : (d.appendedSequence (MarkedBlowupSequenceData.boundaryCenterBlowup d h)).obj d.length
        = (MarkedBlowupSequenceData.boundaryCenterBlowup d h).obj 0 :=
      hc.trans (MarkedBlowupSequenceData.boundary_center_blowup_obj_zero d h).symm
    have s1 : (d.append4 (MarkedBlowupSequenceData.boundaryCenterBlowup d h) hinv).center d.length
        = (((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap
            (MarkedBlowupSequenceData.boundaryCenterBlowup d h).isoZero.inv).comap (eqToHom hc) :=
      MarkedBlowupSequenceData.appendedSequence_center_at_length d (MarkedBlowupSequenceData.boundaryCenterBlowup d h)
    have s2 : (((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap
            (MarkedBlowupSequenceData.boundaryCenterBlowup d h).isoZero.inv).comap (eqToHom hc)
        = (((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap
            (eqToHom (MarkedBlowupSequenceData.boundary_center_blowup_obj_zero d h).symm)).comap (eqToHom hc) := by
      rw [MarkedBlowupSequenceData.boundary_center_blowup_iso_zero_inv]
    have hCenterEq : (((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap
                 (eqToHom (MarkedBlowupSequenceData.boundary_center_blowup_obj_zero d h).symm)).comap (eqToHom hc)
        = ((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap (eqToHom hObjEq) :=
      comap_comp_eqToHom hc (MarkedBlowupSequenceData.boundary_center_blowup_obj_zero d h).symm hObjEq
        ((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0)
    have hCenterComap : ((MarkedBlowupSequenceData.boundaryCenterBlowup d h).center 0).comap (eqToHom hObjEq)
        = (MarkedBlowupSequenceData.terminalBoundaryCenter d).comap (eqToHom hObjEq2) := by
      rw [MarkedBlowupSequenceData.boundary_center_blowup_center_zero]
      rfl
    exact s1.trans (s2.trans (hCenterEq.trans hCenterComap))
  exact key (MarkedBlowupSequenceData.boundaryCenterStep hinv d)
    (MarkedBlowupSequenceData.boundary_center_step_eq_append hinv d h) e

private theorem iterate_after_step_center_at_length {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IsoTransportAxioms.{u})
    (d : MarkedBlowupSequenceData p I m E) (n : ℕ) (hlen : d.length = n)
    (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible d) (r : ℕ) (D : MarkedBlowupSequenceData p I m E)
    (hD : D = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (MarkedBlowupSequenceData.boundaryCenterStep hinv d) r)
    (hObjEq2 : D.obj n = d.obj d.length) :
    D.center n = (MarkedBlowupSequenceData.terminalBoundaryCenter d).comap (eqToHom hObjEq2) := by
  subst hD
  have hLenEq : (MarkedBlowupSequenceData.boundaryCenterStep hinv d).length = n + 1 := by
    rw [MarkedBlowupSequenceData.boundary_center_step_length_of_adm hinv d h, hlen]
  have hn1 : n < (MarkedBlowupSequenceData.boundaryCenterStep hinv d).length := by omega
  have e1 : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
        (MarkedBlowupSequenceData.boundaryCenterStep hinv d) r).obj n
      = (MarkedBlowupSequenceData.boundaryCenterStep hinv d).obj n :=
    (iterate_length_le_and_obj_eq hinv (MarkedBlowupSequenceData.boundaryCenterStep hinv d) r).2 n
      (le_of_lt hn1)
  have hReverseEnd : (MarkedBlowupSequenceData.boundaryCenterStep hinv d).obj n = d.obj d.length :=
    (boundary_center_step_obj_of_le hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [iterate_center_of_lt_length hinv (MarkedBlowupSequenceData.boundaryCenterStep hinv d) n hn1 r e1,
    step_center_at_length hinv d h n hlen.symm hReverseEnd]
  exact comap_comp_eqToHom e1 hReverseEnd hObjEq2 (MarkedBlowupSequenceData.terminalBoundaryCenter d)

theorem boundary_center_sequence_center (hinv : IsoTransportAxioms.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < boundaryCenterStopIndex hinv p I m E) :
    (boundaryCenterSequence hinv p I m E).center n =
      (MarkedBlowupSequenceData.terminalBoundaryCenter
          (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n)).comap
        (eqToHom (boundary_center_sequence_obj hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n).length = n := by
    have h := iterate_length_of_admissible hinv (trivialMarkedData p I m E) n
      (fun j hj => admissible_before_stop_index hinv p I m E j (lt_trans hj hn))
    rw [trivialMarkedData_length, Nat.zero_add] at h
    exact h
  have hMarked : MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) :=
    admissible_before_stop_index hinv p I m E n hn
  have hsplit : boundaryCenterStopIndex hinv p I m E
      = (n + 1) + (boundaryCenterStopIndex hinv p I m E - (n + 1)) := by
    omega
  have h1 : MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E)
        (boundaryCenterStopIndex hinv p I m E)
      = MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E)
          ((n + 1) + (boundaryCenterStopIndex hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : boundaryCenterSequence hinv p I m E =
      MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv
        (MarkedBlowupSequenceData.boundaryCenterStep hinv
          (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n))
        (boundaryCenterStopIndex hinv p I m E - (n + 1)) := by
    rw [boundary_center_sequence_eq_iterate, h1,
      iterate_boundary_center_step_add hinv (trivialMarkedData p I m E) (n + 1)
        (boundaryCenterStopIndex hinv p I m E - (n + 1)),
      MarkedBlowupSequenceData.iterate_boundary_center_step_succ]
  exact iterate_after_step_center_at_length hinv
    (MarkedBlowupSequenceData.iterateBoundaryCenterStep hinv (trivialMarkedData p I m E) n) n
    hlen hMarked (boundaryCenterStopIndex hinv p I m E - (n + 1)) (boundaryCenterSequence hinv p I m E) hseq
    (boundary_center_sequence_obj hinv p I m E n (Nat.le_of_lt hn))

end Sequence2

namespace MarkedBlowupSequenceData

section AuxLemmas15

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def boundaryCenterStopIndexFrom (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) : ℕ :=
  sInf {n : ℕ | BoundaryCenterLengthStable hinv s n}

theorem stop_index_from_eq_sInf (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) :
    boundaryCenterStopIndexFrom hinv s = sInf {n : ℕ | BoundaryCenterLengthStable hinv s n} :=
  rfl

def boundaryCenterSequenceFrom (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) :
    MarkedBlowupSequenceData p I m E :=
  iterateBoundaryCenterStep hinv s (boundaryCenterStopIndexFrom hinv s)

theorem sequence_from_eq_iterate (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) :
    boundaryCenterSequenceFrom hinv s = iterateBoundaryCenterStep hinv s (boundaryCenterStopIndexFrom hinv s) :=
  rfl

theorem not_admissible_of_center_eq_top (s : MarkedBlowupSequenceData p I m E)
    (h : terminalBoundaryCenter s = ⊤) : ¬ BoundaryCenterAdmissible s :=
  fun hs => hs.1 h

theorem stop_index_from_zero_of_not_adm (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (h : ¬ BoundaryCenterAdmissible s) : boundaryCenterStopIndexFrom hinv s = 0 := by
  have h0 : BoundaryCenterLengthStable hinv s 0 := (length_stable_iff_not_admissible hinv s 0).mpr h
  show sInf {n : ℕ | BoundaryCenterLengthStable hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem sequence_from_eq_self_of_not_adm (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (h : ¬ BoundaryCenterAdmissible s) : boundaryCenterSequenceFrom hinv s = s := by
  have h0 : boundaryCenterStopIndexFrom hinv s = 0 := stop_index_from_zero_of_not_adm hinv s h
  show iterateBoundaryCenterStep hinv s (boundaryCenterStopIndexFrom hinv s) = s
  rw [h0, iterate_boundary_center_step_zero]

theorem sequence_from_eq_self_of_center_top (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (h : terminalBoundaryCenter s = ⊤) : boundaryCenterSequenceFrom hinv s = s :=
  sequence_from_eq_self_of_not_adm hinv s (not_admissible_of_center_eq_top s h)

private theorem iterate_step_eq_iterate_succ (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (j : ℕ) :
    iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) j = iterateBoundaryCenterStep hinv s (j + 1) := by
  induction j with
  | zero =>
      show boundaryCenterStep hinv s = iterateBoundaryCenterStep hinv s (0 + 1)
      rw [iterate_boundary_center_step_succ, iterate_boundary_center_step_zero]
  | succ j ih =>
      have h1 : iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) (j + 1)
          = boundaryCenterStep hinv (iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) j) :=
        iterate_boundary_center_step_succ hinv (boundaryCenterStep hinv s) j
      have h2 : iterateBoundaryCenterStep hinv s (j + 1 + 1)
          = boundaryCenterStep hinv (iterateBoundaryCenterStep hinv s (j + 1)) :=
        iterate_boundary_center_step_succ hinv s (j + 1)
      rw [h1, h2, ih]

private theorem stable_step_iff_stable_succ (hinv : IsoTransportAxioms.{u})
    (s : MarkedBlowupSequenceData p I m E) (j : ℕ) :
    BoundaryCenterLengthStable hinv (boundaryCenterStep hinv s) j ↔ BoundaryCenterLengthStable hinv s (j + 1) := by
  have e1 : iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) (j + 1)
      = iterateBoundaryCenterStep hinv s (j + 1 + 1) :=
    iterate_step_eq_iterate_succ hinv s (j + 1)
  have e2 : iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) j
      = iterateBoundaryCenterStep hinv s (j + 1) := iterate_step_eq_iterate_succ hinv s j
  show (iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) (j + 1)).length
      = (iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) j).length ↔
    (iterateBoundaryCenterStep hinv s (j + 1 + 1)).length = (iterateBoundaryCenterStep hinv s (j + 1)).length
  rw [e1, e2]

theorem sequence_from_eq_sequence_from_step (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) (hex : ∃ n : ℕ, BoundaryCenterLengthStable hinv s n) :
    boundaryCenterSequenceFrom hinv s = boundaryCenterSequenceFrom hinv (boundaryCenterStep hinv s) := by
  have hmem : BoundaryCenterLengthStable hinv s (boundaryCenterStopIndexFrom hinv s) := Nat.sInf_mem hex
  have hNonzero : boundaryCenterStopIndexFrom hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ BoundaryCenterAdmissible (iterateBoundaryCenterStep hinv s (boundaryCenterStopIndexFrom hinv s)) :=
      (length_stable_iff_not_admissible hinv s (boundaryCenterStopIndexFrom hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : boundaryCenterStopIndexFrom hinv s = (boundaryCenterStopIndexFrom hinv s - 1) + 1 := by omega
  have hStableSucc : BoundaryCenterLengthStable hinv s ((boundaryCenterStopIndexFrom hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have hStablePred : BoundaryCenterLengthStable hinv (boundaryCenterStep hinv s) (boundaryCenterStopIndexFrom hinv s - 1) :=
    (stable_step_iff_stable_succ hinv s (boundaryCenterStopIndexFrom hinv s - 1)).mpr hStableSucc
  have hStopLe : boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s) ≤ boundaryCenterStopIndexFrom hinv s - 1 :=
    Nat.sInf_le hStablePred
  have hExistsStable : ∃ j : ℕ, BoundaryCenterLengthStable hinv (boundaryCenterStep hinv s) j :=
    ⟨boundaryCenterStopIndexFrom hinv s - 1, hStablePred⟩
  have hStableStop : BoundaryCenterLengthStable hinv (boundaryCenterStep hinv s) (boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s)) :=
    Nat.sInf_mem hExistsStable
  have hStableSuccStop : BoundaryCenterLengthStable hinv s (boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s) + 1) :=
    (stable_step_iff_stable_succ hinv s (boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s))).mp
      hStableStop
  have hStopLeSucc : boundaryCenterStopIndexFrom hinv s ≤ boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s) + 1 :=
    Nat.sInf_le hStableSuccStop
  have hStopEq : boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s) = boundaryCenterStopIndexFrom hinv s - 1 := by omega
  show iterateBoundaryCenterStep hinv s (boundaryCenterStopIndexFrom hinv s)
      = iterateBoundaryCenterStep hinv (boundaryCenterStep hinv s) (boundaryCenterStopIndexFrom hinv (boundaryCenterStep hinv s))
  rw [hStopEq, iterate_step_eq_iterate_succ hinv s (boundaryCenterStopIndexFrom hinv s - 1), ← hN]

theorem sequence_from_eq_from_append_blowup (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (h : BoundaryCenterAdmissible s) (hex : ∃ n : ℕ, BoundaryCenterLengthStable hinv s n) :
    boundaryCenterSequenceFrom hinv s = boundaryCenterSequenceFrom hinv (s.append4 (boundaryCenterBlowup s h) hinv) := by
  rw [← boundary_center_step_eq_append hinv s h]
  exact sequence_from_eq_sequence_from_step hinv s h hex

theorem prefix_boundary_center_sequence_from (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E) :
    s.IsPrefix (boundaryCenterSequenceFrom hinv s) := by
  rw [sequence_from_eq_iterate]
  have h := iterate_prefix_of_le hinv s (Nat.zero_le (boundaryCenterStopIndexFrom hinv s))
  rwa [iterate_boundary_center_step_zero] at h

end AuxLemmas15

end MarkedBlowupSequenceData

section Resolution

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem stop_index_eq_from_trivial (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    boundaryCenterStopIndex hinv p I m E =
      MarkedBlowupSequenceData.boundaryCenterStopIndexFrom hinv (trivialMarkedData p I m E) :=
  rfl

theorem boundary_sequence_eq_from_trivial (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    boundaryCenterSequence hinv p I m E =
      MarkedBlowupSequenceData.boundaryCenterSequenceFrom hinv (trivialMarkedData p I m E) :=
  rfl

theorem boundary_sequence_eq_from_first_step (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible (trivialMarkedData p I m E))
    (hex : ∃ n : ℕ, MarkedBlowupSequenceData.BoundaryCenterLengthStable hinv (trivialMarkedData p I m E) n) :
    boundaryCenterSequence hinv p I m E =
      MarkedBlowupSequenceData.boundaryCenterSequenceFrom hinv
        ((trivialMarkedData p I m E).append4
          (MarkedBlowupSequenceData.boundaryCenterBlowup (trivialMarkedData p I m E) h) hinv) := by
  rw [boundary_sequence_eq_from_trivial]
  exact MarkedBlowupSequenceData.sequence_from_eq_from_append_blowup hinv (trivialMarkedData p I m E) h hex

theorem boundary_sequence_trivial_of_not_adm (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ MarkedBlowupSequenceData.BoundaryCenterAdmissible (trivialMarkedData p I m E)) :
    boundaryCenterSequence hinv p I m E = trivialMarkedData p I m E := by
  rw [boundary_sequence_eq_from_trivial]
  exact MarkedBlowupSequenceData.sequence_from_eq_self_of_not_adm hinv (trivialMarkedData p I m E) h

theorem boundary_sequence_trivial_of_top (hinv : IsoTransportAxioms.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : MarkedBlowupSequenceData.terminalBoundaryCenter (trivialMarkedData p I m E) = ⊤) :
    boundaryCenterSequence hinv p I m E = trivialMarkedData p I m E :=
  boundary_sequence_trivial_of_not_adm hinv p I m E
    (MarkedBlowupSequenceData.not_admissible_of_center_eq_top (trivialMarkedData p I m E) h)

end Resolution

end SchemeGeometry

end
