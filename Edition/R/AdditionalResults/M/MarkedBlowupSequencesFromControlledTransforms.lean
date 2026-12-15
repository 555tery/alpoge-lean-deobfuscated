/- Reading edition
Builds marked blowup sequences from plain ones by recursively dividing pulled-back ideals
by powers of exceptional divisors and tracking boundaries, then proves the cancellation
lemmas needed to show these data are unique.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.P.PrimeSpanProductRadicality
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

noncomputable def BlowupSequenceData.controlledIdeal {X : Scheme.{u}} (d : BlowupSequenceData X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      frobeniusRootMatrix ((d.controlledIdeal I m i).comap (d.map i))
        (exceptionalIdeal (d.map i) (d.center i)) m

@[simp]
theorem BlowupSequenceData.controlledIdeal_zero {X : Scheme.{u}} (d : BlowupSequenceData X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.controlledIdeal I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem BlowupSequenceData.controlledIdeal_succ {X : Scheme.{u}} (d : BlowupSequenceData X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.controlledIdeal I m (i + 1) =
      frobeniusRootMatrix ((d.controlledIdeal I m i).comap (d.map i))
        (exceptionalIdeal (d.map i) (d.center i)) m := rfl

theorem BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ {X : Scheme.{u}} (d : BlowupSequenceData X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (d.map i) (d.center i) ^ m * B =
        (d.controlledIdeal I m i).comap (d.map i)) :
    exceptionalIdeal (d.map i) (d.center i) ^ m * d.controlledIdeal I m (i + 1) =
      (d.controlledIdeal I m i).comap (d.map i) := by
  rw [d.controlledIdeal_succ I m i]
  exact pow_mul_residual_of_exists _ _ m h

noncomputable def BlowupSequenceData.boundaryList2 {X : Scheme.{u}} (d : BlowupSequenceData X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.boundaryList2 E i).map (strictTransformIdeal (d.map i) (d.center i)) ++
        [exceptionalIdeal (d.map i) (d.center i)]

@[simp]
theorem BlowupSequenceData.boundaryList_zero {X : Scheme.{u}} (d : BlowupSequenceData X)
    (E : List X.IdealSheafData) :
    d.boundaryList2 E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem BlowupSequenceData.boundaryList_succ {X : Scheme.{u}} (d : BlowupSequenceData X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.boundaryList2 E (i + 1) =
      (d.boundaryList2 E i).map (strictTransformIdeal (d.map i) (d.center i)) ++
        [exceptionalIdeal (d.map i) (d.center i)] := rfl

theorem BlowupSequenceData.boundaryList_length {X : Scheme.{u}} (d : BlowupSequenceData X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.boundaryList2 E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.boundaryList_zero E, List.length_map]
      omega
  | succ j ih =>
      rw [d.boundaryList_succ E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure BlowupSequenceData.MarkedAdmissible {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupSequenceData X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  factorization2 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    exceptionalIdeal (d.map i) (d.center i) ^ m * B =
      (d.controlledIdeal I m i).comap (d.map i)
  stepValid : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ orderLocus (d.controlledIdeal I m i) m
  smooth_component_union_center : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  component_union_has_normal_crossings : ∀ i < d.length,
    CenterHasNormalCrossings (d.proj i ≫ p) (d.center i) (d.boundaryList2 E i)

noncomputable def BlowupSequenceData.toMarked {k : Type u} [Field k] {X : Scheme.{u}}
    (d : BlowupSequenceData X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.MarkedAdmissible p I m E) : MarkedBlowupSequenceData p I m E where
  toBlowupSequenceData := d
  proj := d.proj
  proj_zero := d.proj_zero3
  proj_succ := d.proj_succ
  ideal := d.controlledIdeal I m
  boundary := d.boundaryList2 E
  boundary5 := rfl
  boundary_zero := rfl
  stepValid := h.stepValid
  smooth_component_union_center := h.smooth_component_union_center
  component_union_has_normal_crossings := h.component_union_has_normal_crossings
  idealStep := fun i hi => d.exceptional_pow_mul_controlledIdeal_succ I m i (h.factorization2 i hi)
  boundaryStep := fun i _ => d.boundaryList_succ E i

section ChainBuild

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : BlowupSequenceData X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.MarkedAdmissible p I m E)

@[simp]
theorem BlowupSequenceData.toMarked_toBlowupSequenceData :
    (d.toMarked p I m E h).toBlowupSequenceData = d := rfl

@[simp]
theorem BlowupSequenceData.toMarked_length :
    (d.toMarked p I m E h).length = d.length := rfl

theorem BlowupSequenceData.toMarked_obj (i : ℕ) :
    (d.toMarked p I m E h).obj i = d.obj i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_center (i : ℕ) :
    (d.toMarked p I m E h).center i = d.center i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_map (i : ℕ) :
    (d.toMarked p I m E h).map i = d.map i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_proj (i : ℕ) :
    (d.toMarked p I m E h).proj i = d.proj i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_ideal (i : ℕ) :
    (d.toMarked p I m E h).ideal i = d.controlledIdeal I m i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_boundary (i : ℕ) :
    (d.toMarked p I m E h).boundary i = d.boundaryList2 E i := rfl

@[simp]
theorem BlowupSequenceData.toMarked_toPrincipalization_eq :
    (d.toMarked p I m E h).toPrincipalization2.toBlowupSequence2 = d.toBlowupSequence :=
  MarkedBlowupSequenceData.toPrincipalization_tower _

end ChainBuild

private theorem span_mul_le_of_nonZeroDivisor {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem span_mul_cancel_of_nonZeroDivisor {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (span_mul_le_of_nonZeroDivisor hf h) (span_mul_le_of_nonZeroDivisor hf h.symm)

private theorem stalkIdeal_eq_of_principal_mul_eq {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (h : F * A = F * B) (x : ↥Y) :
    stalkIdeal A x = stalkIdeal B x := by
  obtain ⟨U, f, hxU, hf, hLocal56⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have hFixed : stalkIdeal F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [stalk_ideal_eq_germ_map F x U hxU, hLocal56, Ideal.map_span, Set.image_singleton]
  have hmul : stalkIdeal F x * stalkIdeal A x = stalkIdeal F x * stalkIdeal B x := by
    rw [← stalk_ideal_mul, ← stalk_ideal_mul, h]
  rw [hFixed] at hmul
  exact span_mul_cancel_of_nonZeroDivisor hnzd hmul

private theorem ext_of_stalkIdeal_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, stalkIdeal A x = stalkIdeal B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [stalk_ideal_eq_germ_map A _ V hx, stalk_ideal_eq_germ_map B _ V hx] at key
  exact IsLocalization.map_eq_of_localization_map_eq P.primeCompl key

theorem exceptionalIdeal_isLocallyPrincipal {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : isBlowup f Z) :
    isEffectiveCartierIdeal (exceptionalIdeal f Z) := by
  rw [exceptional_ideal_eq_comap]
  exact isBlowup.isCartier_comap h

theorem isLocallyPrincipal_pow {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (m : ℕ) : isEffectiveCartierIdeal (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, hLocal56⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [hLocal56, Ideal.span_singleton_pow]

theorem mul_left_cancel_of_isLocallyPrincipal {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (h : F * A = F * B) : A = B :=
  ext_of_stalkIdeal_eq (stalkIdeal_eq_of_principal_mul_eq hF h)

theorem pow_mul_left_cancel_of_principal {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : isEffectiveCartierIdeal F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  mul_left_cancel_of_isLocallyPrincipal (isLocallyPrincipal_pow hF m) h

theorem BlowupSequenceData.exceptional_pow_mul_cancel {X : Scheme.{u}} (d : BlowupSequenceData X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : exceptionalIdeal (d.map i) (d.center i) ^ m * A =
      exceptionalIdeal (d.map i) (d.center i) ^ m * B) : A = B :=
  pow_mul_left_cancel_of_principal
    (exceptionalIdeal_isLocallyPrincipal (d.stepSpec i hi)) m h

theorem exists_pow_mul_eq_of_le {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (hmLe11 : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have hExp : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, hExp, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem exists_exceptional_pow_mul_eq {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (hmLe11 : m ≤ e + s)
    (h : exceptionalIdeal π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ s :=
  exists_pow_mul_eq_of_le (exceptionalIdeal π Z) M (Mon.comap π) m s e hmLe11 h

theorem transform_eq_mul_of_monomial {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : isEffectiveCartierIdeal (exceptionalIdeal π Z))
    (hB : B = Mon * A)
    (hB' : exceptionalIdeal π Z ^ m * B' = B.comap π)
    (hA' : exceptionalIdeal π Z ^ s * A' = A.comap π)
    (hC : exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ s) :
    B' = C * A' := by
  refine pow_mul_left_cancel_of_principal hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.comap_mul, ← mul_assoc, hC, mul_assoc, hA']

namespace MarkedBlowupSequenceData

theorem proj_eq_toBlowupSequenceData_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    s.proj i = s.toBlowupSequenceData.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.toBlowupSequenceData.proj_zero3]
  | succ j ih => rw [s.proj_succ j, s.toBlowupSequenceData.proj_succ j, ih]

theorem controlled_boundary_eq_of_unique {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      exceptionalIdeal (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupSequenceData.controlledIdeal I m i = s.ideal i ∧
      s.toBlowupSequenceData.boundaryList2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [BlowupSequenceData.controlledIdeal_zero]
        exact s.boundary5.symm
      · rw [BlowupSequenceData.boundaryList_zero]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [BlowupSequenceData.controlledIdeal_succ, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            exceptionalIdeal (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.idealStep j hj⟩
        exact huniq j hj _ _ (pow_mul_residual_of_exists _ _ m hex) (s.idealStep j hj)
      · rw [BlowupSequenceData.boundaryList_succ, ih2]
        exact (s.boundaryStep j hj).symm

theorem controlled_boundary_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupSequenceData.controlledIdeal I m i = s.ideal i ∧
      s.toBlowupSequenceData.boundaryList2 E i = s.boundary i :=
  s.controlled_boundary_eq_of_unique
    (fun _j hj A B hA hB =>
      s.toBlowupSequenceData.exceptional_pow_mul_cancel hj m A B (hA.trans hB.symm))
    i hi

theorem controlledIdeal_eq_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupSequenceData.controlledIdeal I m i = s.ideal i :=
  (s.controlled_boundary_eq i hi).1

theorem boundary_of_marked_sequence_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.toBlowupSequenceData.boundaryList2 E i = s.boundary i :=
  (s.controlled_boundary_eq i hi).2

theorem toBlowupSequenceData_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) :
    s.toBlowupSequenceData.MarkedAdmissible p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.controlledIdeal_eq_ideal i (le_of_lt hi)]
    exact s.idealStep i hi
  · intro i hi
    rw [s.controlledIdeal_eq_ideal i (le_of_lt hi)]
    exact s.stepValid i hi
  · intro i hi
    have h := s.smooth_component_union_center i hi
    rw [s.proj_eq_toBlowupSequenceData_proj i] at h
    exact h
  · intro i hi
    have h := s.component_union_has_normal_crossings i hi
    rw [s.proj_eq_toBlowupSequenceData_proj i] at h
    rw [s.boundary_of_marked_sequence_eq i (le_of_lt hi)]
    exact h

theorem ofMarkedSequence_controlledIdeal_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.controlledIdeal I m i = s.ideal i :=
  (MarkedBlowupSequenceData.ofMarkedSequence s).controlledIdeal_eq_ideal i hi

theorem ofMarkedSequence_boundaryList_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E)
    (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.boundaryList2 E i = s.boundary i :=
  (MarkedBlowupSequenceData.ofMarkedSequence s).boundary_of_marked_sequence_eq i hi

theorem ofMarkedSequence_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.MarkedAdmissible p I m E :=
  (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData_admissible

end MarkedBlowupSequenceData

end SchemeGeometry
