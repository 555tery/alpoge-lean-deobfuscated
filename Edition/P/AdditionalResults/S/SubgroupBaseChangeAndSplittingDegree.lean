/- Reading edition
Proves compatibility of finite Legendre subgroup data with field embeddings and bounds the
absolute degree of the two-torsion splitting field by six times the base degree.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LegendreArithmeticReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.coreStatements

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G Polynomial WeierstrassCurve.Affine

theorem extended_subgroup_data_map : ExtendedSubgroupMapCompatibility := by
  intro SampleDomain Target9 _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, pointX2 (m P) = φ (pointX2 P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have hSetMapEqImage : nonzeroSubgroupPoints (φ l) (C.map m) = m '' nonzeroSubgroupPoints l C := by
    have h0 : nonzeroSubgroupPoints (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (nonzeroSubgroupPoints l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : SampleDomain → SampleDomain) (g' : Target9 → Target9), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ nonzeroSubgroupPoints (φ l) (C.map m), g' (pointX2 T) = φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (pointX2 T)) := by
    intro g g' hg
    rw [hSetMapEqImage, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (pointX2 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have hCardMap : legendreSubgroupCard (φ l) (C.map m) = legendreSubgroupCard l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have hCardCastMap : ((legendreSubgroupCard (φ l) (C.map m) : ℕ) : Target9) = φ (legendreSubgroupCard l C : SampleDomain) := by rw [hCardMap, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have hScalarMap : legendreA2Coeff (φ l) = φ (legendreA2Coeff l) := by simp [legendreA2Coeff]
  have hsx : subgroupXSum (φ l) (C.map m) = φ (subgroupXSum l C) := by
    unfold subgroupXSum; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have hMappedValue : subgroupDerivativeSum (φ l) (C.map m) = φ (subgroupDerivativeSum l C) := by
    unfold subgroupDerivativeSum
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have hMappedResult : subgroupCubicMoment (φ l) (C.map m) = φ (subgroupCubicMoment l C) := by
    unfold subgroupCubicMoment
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨hCardMap, ?_, ?_, ?_⟩, hsx, hMappedValue, hMappedResult, by simp [g, hMappedValue, hMappedResult, hScalarMap, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [legendreFiveTuple]
    · simp [legendreFiveTuple, a, map_ofNat]
    · simp [legendreFiveTuple, P, p, hsx, hCardCastMap, hScalarMap, map_ofNat]
    · simp [legendreFiveTuple, Q, hMappedValue, hCardCastMap, hScalarMap, map_ofNat]
    · simp [legendreFiveTuple, R, hMappedValue, hMappedResult, hCardCastMap, hScalarMap, map_ofNat]
  · unfold subgroupXProduct
    rw [hSetMapEqImage, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (pointX2 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.indicatorWeight
    rw [hSetMapEqImage, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / pointX2 T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem two_torsion_field_degree_le : TwoTorsionFieldDegreeBound := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (PrimeFieldClosure2 W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (PrimeFieldClosure2 W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (PrimeFieldClosure2 W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have hFinrankLeSix : Module.finrank K (PrimeFieldClosure2 W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (PrimeFieldClosure2 W) = Module.finrank ℚ (PrimeFieldClosure2 W) :=
    Module.finrank_mul_finrank ℚ K (PrimeFieldClosure2 W)
  rw [← h7]
  nlinarith



end CyclicIsogenyBounds.F.coreStatements

namespace CyclicIsogenyBounds.F

theorem extended_subgroup_map_compatibility : ExtendedSubgroupMapCompatibility := coreStatements.extended_subgroup_data_map

theorem subgroup_data_map_compatibility : SubgroupDataMapCompatibility := fun SampleDomain Target9 _ _ _ _ _ _ φ l m hm C _ =>
  (extended_subgroup_map_compatibility SampleDomain Target9 φ l m hm C).1

theorem two_torsion_field_degree_bound : TwoTorsionFieldDegreeBound := coreStatements.two_torsion_field_degree_le

end CyclicIsogenyBounds.F
