/- Reading edition
Shows that compatible injective point maps transport nonzero subgroup points, coordinate
sums, and isogeny parameters, and proves uniqueness of equal-sized subgroups in a finite
cyclic group.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {SampleDomain TargetField : Type} [Field SampleDomain] [Field TargetField] [DecidableEq SampleDomain] [DecidableEq TargetField]
  (φ : SampleDomain →+* TargetField) (l : SampleDomain)
  (m : (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt (φ l)).toAffine.Point)

def MapsAffineCoordinates : Prop :=
  ∀ (x y : SampleDomain) (h : (legendreCurveAt l).toAffine.Nonsingular x y),
    ∃ h' : (legendreCurveAt (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem pointX_map (hm : MapsAffineCoordinates φ l m) (P : (legendreCurveAt l).toAffine.Point) : pointX2 (m P) = φ (pointX2 P) := by
  cases P with
  | zero =>
    show pointX2 (m 0) = φ (pointX2 (0 : (legendreCurveAt l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem nonzeroSubgroupPoints_map (hinj : Function.Injective m) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) :
    nonzeroSubgroupPoints (φ l) (C.map m) = m '' nonzeroSubgroupPoints l C := by
  simp only [nonzeroSubgroupPoints, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem finite_nonzeroSubgroupPoints (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] : (nonzeroSubgroupPoints l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (legendreCurveAt l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem eval_f_map (x : SampleDomain) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem legendre_derivative_eval_map (x : SampleDomain) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem finsum_map_pointX (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (g : SampleDomain → SampleDomain) (g' : TargetField → TargetField)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ nonzeroSubgroupPoints (φ l) (C.map m), g' (pointX2 T) = φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (pointX2 T)) := by
  rw [nonzeroSubgroupPoints_map φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (pointX2 T)) = (φ : SampleDomain →+ TargetField) (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (pointX2 T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (finite_nonzeroSubgroupPoints l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [pointX_map φ l m hm, hg]
  rfl

theorem secondJoint_map (hinj : Function.Injective m) (C : AddSubgroup (legendreCurveAt l).toAffine.Point) :
    legendreSubgroupCard (φ l) (C.map m) = legendreSubgroupCard l C :=
  AddSubgroup.card_map_of_injective hinj

theorem isogenyParameters_map (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] (i : Fin 5) :
    legendreFiveTuple (φ l) (C.map m) i = φ (legendreFiveTuple l C i) := by
  have hsx : subgroupXSum (φ l) (C.map m) = φ (subgroupXSum l C) :=
    finsum_map_pointX φ l m hm hinj C id id (fun _ => rfl)
  have hMappedValue : subgroupDerivativeSum (φ l) (C.map m) = φ (subgroupDerivativeSum l C) := by
    unfold subgroupDerivativeSum
    exact finsum_map_pointX φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (legendre_derivative_eval_map φ l)
  have hMappedResult : subgroupCubicMoment (φ l) (C.map m) = φ (subgroupCubicMoment l C) := by
    unfold subgroupCubicMoment
    exact finsum_map_pointX φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, eval_f_map φ l, legendre_derivative_eval_map φ l])
  have ho : ((legendreSubgroupCard (φ l) (C.map m) : ℕ) : TargetField) = φ (legendreSubgroupCard l C : SampleDomain) := by
    rw [secondJoint_map φ l m hinj C, map_natCast]
  have hScalarMap : legendreA2Coeff (φ l) = φ (legendreA2Coeff l) := by simp [legendreA2Coeff]
  fin_cases i
  · rfl
  · simp [legendreFiveTuple, a, map_div₀, map_ofNat]
  · simp only [legendreFiveTuple, P, p]
    rw [hsx, ho, hScalarMap]; simp [map_div₀, map_ofNat]
  · simp only [legendreFiveTuple, Q]
    rw [hMappedValue, ho, hScalarMap]; simp [map_div₀, map_ofNat]
  · simp only [legendreFiveTuple, R]
    rw [hMappedValue, hMappedResult, ho, hScalarMap]; simp [map_div₀, map_ofNat]

theorem subgroupPolynomial_map (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C] :
    subgroupXProduct (φ l) (C.map m) = (subgroupXProduct l C).map φ := by
  unfold subgroupXProduct
  rw [nonzeroSubgroupPoints_map φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (pointX2 T)))
    (Polynomial.mapRingHom φ).toMonoidHom (finite_nonzeroSubgroupPoints l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [pointX_map φ l m hm]
  simp

end Nat

theorem eq_of_card_eq_in_finite_cyclic {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound
