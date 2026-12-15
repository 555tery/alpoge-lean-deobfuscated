/- Reading edition
Defines prefixes of marked blowup sequences, proves that appending preserves the prefix,
and derives step and stabilization formulas for two recursive resolution loops.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem comap_eqToHom_self {X : Scheme.{u}} (h : X = X) (J : X.IdealSheafData) :
    J.comap (eqToHom h) = J := by
  simp

private theorem comap_eqToHom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (J : Z.IdealSheafData) :
    (J.comap (eqToHom h2)).comap (eqToHom h1) = J.comap (eqToHom (h1.trans h2)) := by
  subst h1
  subst h2
  simp

private theorem map_comap_eqToHom_self {X : Scheme.{u}} (h : X = X) (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eqToHom_self]

private theorem map_comap_eqToHom_trans {X Y Z : Scheme.{u}} (h1 : X = Y) (h2 : Y = Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h1)) (List.map (fun D => D.comap (eqToHom h2)) L)
      = List.map (fun D => D.comap (eqToHom (h1.trans h2))) L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih, comap_eqToHom_trans]

private theorem eq_comp_of_eq_symm_comp {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (h : A = B)
    (hg : g = eqToHom h.symm ≫ f) : f = eqToHom h ≫ g := by
  subst h
  simp only [eqToHom_refl, Category.id_comp] at hg ⊢
  exact hg.symm

private theorem center_comap_of_sequence_eq {X : Scheme.{u}} {d d' : BlowupSequenceData X} (hd : d = d')
    (i : ℕ) (hobj : d.obj i = d'.obj i) :
    d.center i = (d'.center i).comap (eqToHom hobj) := by
  subst hd
  exact (comap_eqToHom_self hobj _).symm

private theorem map_comm_of_sequence_eq {X : Scheme.{u}} {d d' : BlowupSequenceData X} (hd : d = d')
    (i : ℕ) (h0 : d.obj i = d'.obj i) (h1 : d.obj (i + 1) = d'.obj (i + 1)) :
    d.map i ≫ eqToHom h0 = eqToHom h1 ≫ d'.map i := by
  subst hd
  simp

private theorem transport_map_comm_square {A B A' B' A'' B'' : Scheme.{u}}
    (f : A ⟶ B) (M : A'' ⟶ B'') (N : A' ⟶ B')
    (c0 : B'' = B') (c1 : A'' = A') (a : A' = A) (b : B = B')
    (hIndexZero2 : B = B'') (hi1 : A = A'')
    (hSquare6 : M ≫ eqToHom c0 = eqToHom c1 ≫ N)
    (L : N = eqToHom a ≫ f ≫ eqToHom b) :
    f ≫ eqToHom hIndexZero2 = eqToHom hi1 ≫ M := by
  subst b
  subst c0
  subst a
  subst c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hSquare6 L ⊢
  exact L.symm.trans hSquare6.symm

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

structure IsPrefix (s t : MarkedBlowupSequenceData p I m E) : Prop where
  length_le : s.length ≤ t.length
  obj_eq : ∀ i ≤ s.length, s.obj i = t.obj i
  proj_eq : ∀ (i : ℕ) (hi : i ≤ s.length), s.proj i = eqToHom (obj_eq i hi) ≫ t.proj i
  ideal_eq : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.ideal i = (t.ideal i).comap (eqToHom (obj_eq i hi))
  boundary_def : ∀ (i : ℕ) (hi : i ≤ s.length),
    s.boundary i = List.map (fun D => D.comap (eqToHom (obj_eq i hi))) (t.boundary i)
  center_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.center i = (t.center i).comap (eqToHom (obj_eq i (Nat.le_of_lt hi)))
  map_eq : ∀ (i : ℕ) (hi : i < s.length),
    s.map i ≫ eqToHom (obj_eq i (Nat.le_of_lt hi)) =
      eqToHom (obj_eq (i + 1) (Nat.succ_le_of_lt hi)) ≫ t.map i

theorem IsPrefix.refl2 (s : MarkedBlowupSequenceData p I m E) : s.IsPrefix s := by
  refine ⟨le_rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp
  · intro i hi
    exact (comap_eqToHom_self _ _).symm
  · intro i hi
    exact (map_comap_eqToHom_self _ _).symm
  · intro i hi
    exact (comap_eqToHom_self _ _).symm
  · intro i hi
    simp

theorem IsPrefix.trans {s t r : MarkedBlowupSequenceData p I m E} (h : s.IsPrefix t)
    (h' : t.IsPrefix r) : s.IsPrefix r := by
  have hlen : s.length ≤ t.length := h.length_le
  have hobj : ∀ i ≤ s.length, s.obj i = r.obj i := fun i hi =>
    (h.obj_eq i hi).trans (h'.obj_eq i (hi.trans hlen))
  refine ⟨hlen.trans h'.length_le, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h.proj_eq i hi, h'.proj_eq i (hi.trans hlen), ← Category.assoc, eqToHom_trans]
  · intro i hi
    rw [h.ideal_eq i hi, h'.ideal_eq i (hi.trans hlen), comap_eqToHom_trans]
  · intro i hi
    rw [h.boundary_def i hi, h'.boundary_def i (hi.trans hlen), map_comap_eqToHom_trans]
  · intro i hi
    rw [h.center_eq i hi, h'.center_eq i (lt_of_lt_of_le hi hlen), comap_eqToHom_trans]
  · intro i hi
    have hi' : i < t.length := lt_of_lt_of_le hi hlen
    rw [← eqToHom_trans (h.obj_eq i (Nat.le_of_lt hi)) (h'.obj_eq i (Nat.le_of_lt hi')),
      ← eqToHom_trans (h.obj_eq (i + 1) (Nat.succ_le_of_lt hi))
        (h'.obj_eq (i + 1) (Nat.succ_le_of_lt hi')),
      ← Category.assoc, h.map_eq i hi, Category.assoc, h'.map_eq i hi', ← Category.assoc]

theorem is_prefix_append (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u}) : s.IsPrefix (s.append4 t hinv) := by
  have hobj : ∀ i ≤ s.length, s.obj i = (s.append4 t hinv).obj i := fun i hi =>
    (s.append_obj_of_le t hinv hi).symm
  have hBounded3 : (s.append4 t hinv).toBlowupSequenceData = s.appendedSequence t := s.append_toBlowupSequenceData t hinv
  refine ⟨?_, hobj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MarkedBlowupSequenceData.append_length]
    exact Nat.le_add_right _ _
  · intro i hi
    have key : (s.append4 t hinv).proj i = eqToHom (hobj i hi).symm ≫ s.proj i := by
      rw [s.append_proj t hinv i]
      exact s.appendProj_of_le t hi
    exact eq_comp_of_eq_symm_comp (s.proj i) ((s.append4 t hinv).proj i) (hobj i hi) key
  · intro i hi
    have key : (s.append4 t hinv).ideal i = (s.ideal i).comap (eqToHom (hobj i hi).symm) := by
      rw [s.append_ideal t hinv i]
      exact s.appendIdeal_of_le t hi
    rw [key, comap_eqToHom_trans, comap_eqToHom_self]
  · intro i hi
    have key : (s.append4 t hinv).boundary i =
        List.map (fun D => D.comap (eqToHom (hobj i hi).symm)) (s.boundary i) := by
      rw [s.append_boundary t hinv i]
      exact s.appendBoundary_of_le t hi
    rw [key, map_comap_eqToHom_trans, map_comap_eqToHom_self]
  · intro i hi
    rw [center_comap_of_sequence_eq hBounded3 i (congrArg (fun d => BlowupSequenceData.obj d i) hBounded3),
      s.appendedSequence_center_of_lt t hi, comap_eqToHom_trans, comap_eqToHom_trans, comap_eqToHom_self]
  · intro i hi
    have c0 : (s.append4 t hinv).obj i = (s.appendedSequence t).obj i :=
      congrArg (fun d => BlowupSequenceData.obj d i) hBounded3
    have c1 : (s.append4 t hinv).obj (i + 1) = (s.appendedSequence t).obj (i + 1) :=
      congrArg (fun d => BlowupSequenceData.obj d (i + 1)) hBounded3
    exact transport_map_comm_square (s.map i) ((s.append4 t hinv).map i) ((s.appendedSequence t).map i)
      c0 c1 _ _ _ _ (map_comm_of_sequence_eq hBounded3 i c0 c1) (s.appendedSequence_map_of_lt t hi)

end MarkedBlowupSequenceData

section Invariants

def terminalResidualIdeal (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  residualPart (s.boundary s.length) (s.ideal s.length)

def terminalResidualOrder (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : ℕ :=
  orderSup (terminalResidualIdeal T s)

def ResidualStepEnabled (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : Prop :=
  T.mult ≤ terminalResidualOrder T s ∧
    (orderLocus (terminalResidualIdeal T s) (terminalResidualOrder T s)).Nonempty

theorem residual_step_enabled_iff (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    ResidualStepEnabled T s ↔
      T.mult ≤ terminalResidualOrder T s ∧
        (orderLocus (terminalResidualIdeal T s) (terminalResidualOrder T s)).Nonempty :=
  Iff.rfl

def residualOrderOnMarkedLocus (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : ℕ :=
  orderSupOn (terminalResidualIdeal T s) (orderLocus (s.ideal s.length) T.mult)

def MixedStepEnabled (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : Prop :=
  1 ≤ residualOrderOnMarkedLocus T s

theorem mixed_step_enabled_iff (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    MixedStepEnabled T s ↔ 1 ≤ residualOrderOnMarkedLocus T s :=
  Iff.rfl

def mixedPowerIdeal (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (s.obj s.length).IdealSheafData :=
  terminalResidualIdeal T s ^ T.mult ⊔ s.ideal s.length ^ residualOrderOnMarkedLocus T s

theorem terminal_problem_dim (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (terminalResolutionProblem T s J μ).dim = schemeDimNat (s.obj s.length) :=
  rfl

end Invariants

section Call

def recursiveTerminalResolution (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim) :
    MarkedBlowupSequence (s.proj s.length ≫ T.structureMap2) J μ (s.boundary s.length) :=
  rc (terminalResolutionProblem T s J μ) hd

theorem append_recursive_of_dim_le2 (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim) :
    appendRecursiveResolution hinv T rc s J μ = appendIfRemarkable hinv s J μ (recursiveTerminalResolution T rc s J μ hd) := by
  unfold appendRecursiveResolution recursiveTerminalResolution
  rw [dif_pos hd]

theorem append_recursive_of_not_dim_le (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : ¬ (terminalResolutionProblem T s J μ).dim ≤ T.dim) :
    appendRecursiveResolution hinv T rc s J μ = s := by
  unfold appendRecursiveResolution
  rw [dif_neg hd]

theorem append_recursive_of_compatible (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim)
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence (recursiveTerminalResolution T rc s J μ hd)).toBlowupSequenceData.MarkedAdmissible
      (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length)) :
    appendRecursiveResolution hinv T rc s J μ =
      s.append4
        ((MarkedBlowupSequenceData.ofMarkedSequence (recursiveTerminalResolution T rc s J μ hd)).toBlowupSequenceData.toMarked
          (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length) hm)
        hinv := by
  have hr : tryRemarkSequence s J μ (recursiveTerminalResolution T rc s J μ hd) =
      some ((MarkedBlowupSequenceData.ofMarkedSequence (recursiveTerminalResolution T rc s J μ hd)).toBlowupSequenceData.toMarked
        (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length) hm) := by
    unfold tryRemarkSequence
    exact dif_pos hm
  rw [append_recursive_of_dim_le2 hinv T rc s J μ hd]
  unfold appendIfRemarkable
  rw [hr]

end Call

section ChartLemmas2

variable (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
  (rc : ∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3)

def residualResolutionStep (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  appendRecursiveResolution hinv T rc s (terminalResidualIdeal T s) (terminalResidualOrder T s)

def mixedResolutionStep (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary :=
  appendRecursiveResolution hinv T rc s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)

theorem residual_loop_zero :
    iterateGlobalResidualOrder hinv T rc 0 = trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary :=
  rfl

theorem residual_loop_succ_of_enabled (f : ℕ) (h : ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc f)) :
    iterateGlobalResidualOrder hinv T rc (f + 1) = residualResolutionStep hinv T rc (iterateGlobalResidualOrder hinv T rc f) := by
  rw [iterateGlobalResidualOrder]
  exact if_pos h

theorem residual_loop_succ_of_disabled (f : ℕ) (h : ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc f)) :
    iterateGlobalResidualOrder hinv T rc (f + 1) = iterateGlobalResidualOrder hinv T rc f := by
  rw [iterateGlobalResidualOrder]
  exact if_neg h

theorem residual_loop_stable_of_disabled (f : ℕ) (h : ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc f)) :
    ∀ g, f ≤ g → iterateGlobalResidualOrder hinv T rc g = iterateGlobalResidualOrder hinv T rc f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc n) := by
      rw [ih]
      exact h
    rw [residual_loop_succ_of_disabled hinv T rc n hn']
    exact ih

theorem residual_loop_stable_of_earlier_stop (F : ℕ)
    (h : ∃ f ≤ F, ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc f)) :
    ∀ g, F ≤ g → iterateGlobalResidualOrder hinv T rc g = iterateGlobalResidualOrder hinv T rc F := by
  obtain ⟨f, hLeF, hf⟩ := h
  intro g hg
  have key := residual_loop_stable_of_disabled hinv T rc f hf
  rw [key g (hLeF.trans hg), key F hLeF]

theorem residual_phase_eq_loop :
    globalResidualOrderPhase hinv T rc =
      iterateGlobalResidualOrder hinv T rc (orderSup (residualPart T.boundary T.ideal) + 1) :=
  rfl

theorem mixed_loop_zero (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    iterateResidualOrderOnLocus hinv T rc s₀ 0 = s₀ :=
  rfl

theorem mixed_loop_succ_of_enabled (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (f : ℕ) (h : MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ f)) :
    iterateResidualOrderOnLocus hinv T rc s₀ (f + 1) =
      mixedResolutionStep hinv T rc (iterateResidualOrderOnLocus hinv T rc s₀ f) := by
  rw [iterateResidualOrderOnLocus]
  exact if_pos h

theorem mixed_loop_succ_of_disabled
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ f)) :
    iterateResidualOrderOnLocus hinv T rc s₀ (f + 1) = iterateResidualOrderOnLocus hinv T rc s₀ f := by
  rw [iterateResidualOrderOnLocus]
  exact if_neg h

theorem mixed_loop_stable_of_disabled
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (f : ℕ) (h : ¬ MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ f)) :
    ∀ g, f ≤ g → iterateResidualOrderOnLocus hinv T rc s₀ g = iterateResidualOrderOnLocus hinv T rc s₀ f := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hn' : ¬ MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ n) := by
      rw [ih]
      exact h
    rw [mixed_loop_succ_of_disabled hinv T rc s₀ n hn']
    exact ih

theorem mixed_loop_stable_of_earlier_stop
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (F : ℕ)
    (h : ∃ f ≤ F, ¬ MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ f)) :
    ∀ g, F ≤ g → iterateResidualOrderOnLocus hinv T rc s₀ g = iterateResidualOrderOnLocus hinv T rc s₀ F := by
  obtain ⟨f, hLeF, hf⟩ := h
  intro g hg
  have key := mixed_loop_stable_of_disabled hinv T rc s₀ f hf
  rw [key g (hLeF.trans hg), key F hLeF]

theorem mixed_phase_eq_loop :
    residualOrderOnLocusPhase hinv T rc =
      iterateResidualOrderOnLocus hinv T rc (globalResidualOrderPhase hinv T rc)
        (residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T rc) + 1) :=
  rfl

theorem final_sequence_eq_append :
    appendBoundaryPhase hinv T rc =
      (residualOrderOnLocusPhase hinv T rc).append4
        (MarkedBlowupSequenceData.ofMarkedSequence
          (boundaryCenterAlgorithm hinv
            (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T rc)
              ((residualOrderOnLocusPhase hinv T rc).ideal (residualOrderOnLocusPhase hinv T rc).length) T.mult)))
        hinv :=
  rfl

theorem principalization_of_locus_nonempty (h : (orderLocus T.ideal T.mult).Nonempty) :
    boundaryResidualResolution hinv T rc = (appendBoundaryPhase hinv T rc).toPrincipalization2 := by
  unfold boundaryResidualResolution
  rw [if_neg h.ne_empty]

end ChartLemmas2

end SchemeGeometry

end
