/- Reading edition
Descends a noninteger lattice multiplier to an additive endomorphism of algebraic Legendre
points and supplies a rational formula for its x-coordinate to establish nonscalarity.
-/

import Mathlib
import P.AdditionalResults.L.LatticeScalarCurveEndomorphism
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

section HasBoundedAnnihilatingPolynomial

variable {K : Type} [Field K] [NumberField K]

theorem closure_element_algebraic_over_rat (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem embedded_element_algebraic_over_rat2 (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := closure_element_algebraic_over_rat w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem exists_preimage_of_algebraic2 (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end HasBoundedAnnihilatingPolynomial

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def legendrePointEmbedding : (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt (ι l)).toAffine.Point :=
  (CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure K) ℂ ι l).choose

theorem legendre_point_embedding_injective : Function.Injective (legendrePointEmbedding ι l) :=
  (CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem legendre_point_embedding_some (x y : AlgebraicClosure K) (h : (legendreCurveAt l).toAffine.Nonsingular x y) :
    ∃ h' : (legendreCurveAt (ι l)).toAffine.Nonsingular (ι x) (ι y), legendrePointEmbedding ι l (.some x y h) = .some _ _ h' :=
  (CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem embedded_nonsingular_iff (x y : AlgebraicClosure K) :
    (legendreCurveAt (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (legendreCurveAt l).toAffine.Nonsingular x y := by
  have hW : (legendreCurveAt l).toAffine.map ι = (legendreCurveAt (ι l)).toAffine := by
    ext <;> simp [legendreCurveAt, legendreA2Coeff]
  rw [← hW]
  exact (legendreCurveAt l).toAffine.map_nonsingular ι.injective x y

theorem some_mem_range_of_algebraic (x y : ℂ) (h : (legendreCurveAt (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (legendrePointEmbedding ι l).range := by
  obtain ⟨a, rfl⟩ := exists_preimage_of_algebraic2 ι x hx
  obtain ⟨b, rfl⟩ := exists_preimage_of_algebraic2 ι y hy
  have hab := (embedded_nonsingular_iff ι l a b).mp h
  obtain ⟨h', e⟩ := legendre_point_embedding_some ι l a b hab
  exact ⟨_, e⟩

theorem coords_algebraic_of_mem_range (R : (legendreCurveAt (ι l)).toAffine.Point) (hR : R ∈ (legendrePointEmbedding ι l).range) :
    IsAlgebraic ℚ (pointX2 R) ∧ IsAlgebraic ℚ (CyclicIsogenyBounds.V.hInvLogMulLe R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (pointX2 (legendrePointEmbedding ι l 0)) ∧ IsAlgebraic ℚ (CyclicIsogenyBounds.V.hInvLogMulLe (legendrePointEmbedding ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := legendre_point_embedding_some ι l x y h
    rw [e]; exact ⟨embedded_element_algebraic_over_rat2 ι x, embedded_element_algebraic_over_rat2 ι y⟩

theorem torsion_mem_embedding_range (T : (legendreCurveAt (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (legendrePointEmbedding ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_torsion_coords_algebraic (ι l) (embedded_element_algebraic_over_rat2 ι l) x y h hT
    exact some_mem_range_of_algebraic ι l x y h hx hy

theorem algebraic_iff_mem_rat_closure (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section IsogenyAux

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : ad_cube_zero_real_cast L (legendreA2Coeff (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem lattice_subgroup_mem_embedding_range (hβ : β ≠ 0) (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (legendreCurveAt (ι l)).toAffine.Point) (hT : T ∈ latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l))) :
    T ∈ (legendrePointEmbedding ι l).range := by
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective (ι l) L hf
  have := finite_lattice_subgroup (ι l) L (rescalePeriods L β hβ) logHeight_add_le_add hKer (lattice_le_rescaled_of_stable L β hβ hBetaAux7)
  apply torsion_mem_embedding_range ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l))))
  have hk := h1.addOrderOf_pos
  have hTorsion2 := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)))) • T = 0 := by
    have := congrArg Subtype.val hTorsion2; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem lattice_multiplier_mem_rat_closure (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← algebraic_iff_mem_rat_closure]
  exact ((is_integral_of_lattice_stable L β hBetaAux7).tower_top (A := ℚ)).isAlgebraic

theorem multiplier_map_mem_embedding_range (hβ : β ≠ 0) (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (legendreCurveAt l).toAffine.Point) :
    squareInterp (ι l) L hf β hBetaAux7 (legendrePointEmbedding ι l Q) ∈ (legendrePointEmbedding ι l).range := by
  obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective (ι l) L hf
  set L' := rescalePeriods L β hβ with hL'
  have hLatticeLe := lattice_le_rescaled_of_stable L β hβ hBetaAux7
  have := finite_lattice_subgroup (ι l) L L' logHeight_add_le_add hKer hLatticeLe
  have hA : ∀ R ∈ (legendrePointEmbedding ι l).range, pointX2 R ∈ algebraicClosure ℚ ℂ ∧
      CyclicIsogenyBounds.V.hInvLogMulLe R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := coords_algebraic_of_mem_range ι l R hR
    exact ⟨(algebraic_iff_mem_rat_closure _).mp a, (algebraic_iff_mem_rat_closure _).mp b⟩
  have hLatticeMem3 := lattice_subgroup_mem_embedding_range ι l L hf β hβ hBetaAux7
  have hAux2 := lattice_multiplier_mem_rat_closure L β hBetaAux7
  have hAlgebraic : legendreA2Coeff (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [legendreA2Coeff]; exact neg_mem (add_mem (one_mem _) ((algebraic_iff_mem_rat_closure _).mp (embedded_element_algebraic_over_rat2 ι l)))
  have hP : legendrePointEmbedding ι l Q ∈ (legendrePointEmbedding ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (legendrePointEmbedding ι l Q)
  rw [← hz, scalar_endomorphism_uniformization]
  by_cases hZNotMem2 : z ∈ L'.lattice
  · rw [(hKer _).mpr ((mem_rescaled_lattice_iff L β hβ z).mp hZNotMem2)]; exact ⟨0, map_zero _⟩
  have hZNotMemL : z ∉ L.lattice := fun h => hZNotMem2 (hLatticeLe h)
  have hBetaZNotMem : β * z ∉ L.lattice := fun h => hZNotMem2 ((mem_rescaled_lattice_iff L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := uniformization_eq_affine_of_off_lattice (ι l) L hKer (β * z) hBetaZNotMem
  rw [e2]
  rw [← hz] at hP
  have hSubgroup : ∀ T ∈ latticeImageSubgroup L L' (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)),
      uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) z + T ∈ (legendrePointEmbedding ι l).range :=
    fun T hT => add_mem hP (hLatticeMem3 T hT)
  apply some_mem_range_of_algebraic
  · rw [algebraic_iff_mem_rat_closure]
    have e := overlattice_x_eq_translate_sum (ι l) L L' logHeight_add_le_add hKer hLatticeLe z hZNotMem2
    have ex : hxPowPos L (legendreA2Coeff (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - legendreA2Coeff (ι l) / 3) +
        β⁻¹ ^ 2 * (legendreA2Coeff (ι l) / 3) - legendreA2Coeff (ι l) / 3 := by
      simp only [hxPowPos]; rw [weierstrass_p_mul_scalar L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem hAux2) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (hSubgroup T ?_)).1 (hA _ (hLatticeMem3 T ?_)).1)))
      (mul_mem (pow_mem (inv_mem hAux2) 2) (div_mem hAlgebraic h3))) (div_mem hAlgebraic h3)
    · rw [mem_nonzero_toFinset] at hT; exact hT.1
    · rw [mem_nonzero_toFinset] at hT; exact hT.1
  · rw [algebraic_iff_mem_rat_closure]
    have e := overlattice_y_eq_translate_sum (ι l) L L' logHeight_add_le_add hKer hLatticeLe z hZNotMem2
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have hScale : weierstrassY2 L (β * z) = β⁻¹ ^ 3 * weierstrassY2 L' z := by
      simp only [weierstrassY2]; rw [deriv_weierstrass_p_mul_scalar L β hβ z, ← hL']; ring
    rw [hScale, e]
    refine mul_mem (pow_mem (inv_mem hAux2) 3) (sum_mem fun T hT => (hA _ (hSubgroup T ?_)).2)
    simpa using hT

def descendedEndomorphism (hβ : β ≠ 0) (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 Q).choose) (by
    intro P Q
    apply legendre_point_embedding_injective ι l
    have h1 := (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 (P + Q)).choose_spec
    have h2 := (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 P).choose_spec
    have h3 := (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 Q).choose_spec
    calc _ = squareInterp (ι l) L hf β hBetaAux7 (legendrePointEmbedding ι l (P + Q)) := h1
      _ = squareInterp (ι l) L hf β hBetaAux7 (legendrePointEmbedding ι l P) + squareInterp (ι l) L hf β hBetaAux7 (legendrePointEmbedding ι l Q) := by
          rw [map_add, map_add]
      _ = legendrePointEmbedding ι l (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 P).choose +
          legendrePointEmbedding ι l (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem embed_descended_endomorphism (hβ : β ≠ 0) (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (legendreCurveAt l).toAffine.Point) :
    legendrePointEmbedding ι l (descendedEndomorphism ι l L hf β hβ hBetaAux7 Q) = squareInterp (ι l) L hf β hBetaAux7 (legendrePointEmbedding ι l Q) :=
  (multiplier_map_mem_embedding_range ι l L hf β hβ hBetaAux7 Q).choose_spec

end IsogenyAux

section IntegerVanishing

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem point_x_embedding (T : (legendreCurveAt l).toAffine.Point) : pointX2 (legendrePointEmbedding ι l T) = ι (pointX2 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show pointX2 (legendrePointEmbedding ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := legendre_point_embedding_some ι l x y h
    rw [e]; rfl

theorem legendre_cubic_eval_embedding (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [eval_legendre, eval_legendre]; simp

theorem eval_derivative_map (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [eval_derivative_legendre, eval_derivative_legendre]; simp [map_ofNat]

end IntegerVanishing

section FieldRepresentation

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : ad_cube_zero_real_cast L (legendreA2Coeff (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (hBetaAux7 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def pulledBackLatticeSubgroup : AddSubgroup (legendreCurveAt l).toAffine.Point :=
  (latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l))).comap (legendrePointEmbedding ι l)

include hf hBetaAux7 in
theorem pulled_back_subgroup_finite : Finite (pulledBackLatticeSubgroup ι l L β hβ) := by
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective (ι l) L hf
  have := finite_lattice_subgroup (ι l) L (rescalePeriods L β hβ) logHeight_add_le_add hKer (lattice_le_rescaled_of_stable L β hβ hBetaAux7)
  exact Finite.of_injective (fun T : pulledBackLatticeSubgroup ι l L β hβ =>
    (⟨legendrePointEmbedding ι l T, T.2⟩ : latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l))))
    (fun a b h => Subtype.ext (legendre_point_embedding_injective ι l (congrArg Subtype.val h)))

def algebraicMultiplier : AlgebraicClosure K := (exists_preimage_of_algebraic2 ι β ((algebraic_iff_mem_rat_closure β).mpr (lattice_multiplier_mem_rat_closure L β hBetaAux7))).choose

theorem embed_algebraic_multiplier : ι (algebraicMultiplier ι L β hBetaAux7) = β :=
  (exists_preimage_of_algebraic2 ι β ((algebraic_iff_mem_rat_closure β).mpr (lattice_multiplier_mem_rat_closure L β hBetaAux7))).choose_spec

def hLambdaR [Finite (pulledBackLatticeSubgroup ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((algebraicMultiplier ι L β hBetaAux7)⁻¹ ^ 2) *
    (CyclicIsogenyBounds.V.translationSum l (pulledBackLatticeSubgroup ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (legendreA2Coeff l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (legendreA2Coeff l / 3)

def subgroupXPolynomial [Finite (pulledBackLatticeSubgroup ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (nonzeroSubgroupPoints_finite l (pulledBackLatticeSubgroup ι l L β hβ)).toFinset, (X - C (pointX2 T))

theorem subgroup_sum_eq_pullback_sum [Finite (pulledBackLatticeSubgroup ι l L β hβ)]
    [Finite (latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)))]
    (hLatticeMem3 : ∀ T ∈ latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)), T ∈ (legendrePointEmbedding ι l).range)
    (g : (legendreCurveAt (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (nonzeroSubgroupPoints_finite (ι l) (latticeImageSubgroup L (rescalePeriods L β hβ) (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)))).toFinset, g T =
      ∑ T ∈ (nonzeroSubgroupPoints_finite l (pulledBackLatticeSubgroup ι l L β hβ)).toFinset, g (legendrePointEmbedding ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => legendrePointEmbedding ι l T)
  · intro T hT
    rw [mem_nonzero_toFinset] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (legendre_point_embedding_injective ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact legendre_point_embedding_injective ι l h
  · intro T hT
    rw [mem_nonzero_toFinset] at hT
    obtain ⟨T', rfl⟩ := hLatticeMem3 T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [mem_nonzero_toFinset]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem descended_endomorphism_x_formula [Finite (pulledBackLatticeSubgroup ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (legendreCurveAt l).toAffine.Nonsingular x y)
    (hb : ((hLambdaR ι l L β hβ hBetaAux7).denom * subgroupXPolynomial ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (legendreCurveAt l).toAffine.Nonsingular
      (((hLambdaR ι l L β hβ hBetaAux7).num * subgroupXPolynomial ι l L β hβ).eval x /
        ((hLambdaR ι l L β hβ hBetaAux7).denom * subgroupXPolynomial ι l L β hβ).eval x) y'),
      descendedEndomorphism ι l L hf β hβ hBetaAux7 (.some x y h) = .some _ _ h' := by
  obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective (ι l) L hf
  set L' := rescalePeriods L β hβ with hL'
  have hLatticeLe := lattice_le_rescaled_of_stable L β hβ hBetaAux7
  have := finite_lattice_subgroup (ι l) L L' logHeight_add_le_add hKer hLatticeLe
  set latticeImage := latticeImageSubgroup L L' (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) with hC4
  have hLatticeMem3 := lattice_subgroup_mem_embedding_range ι l L hf β hβ hBetaAux7
  rw [eval_mul] at hb
  obtain ⟨hdx, hNonzero⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := legendre_point_embedding_some ι l x y h
  obtain ⟨z, hz⟩ := hsurj (legendrePointEmbedding ι l (.some x y h))
  have hZNotMemL : z ∉ L.lattice := by
    intro hm
    rw [(hKer z).mpr hm, e1] at hz
    cases hz
  obtain ⟨hFst, hSnd⟩ := uniformization_eq_affine_of_off_lattice (ι l) L hKer z hZNotMemL
  have hxz : hxPowPos L (legendreA2Coeff (ι l)) z = ι x := by
    have := hz; rw [e1, hSnd] at this; simp only [Point.some.injEq] at this; exact this.1
  have hZNotMem2 : z ∉ L'.lattice := by
    intro hm
    apply hNonzero
    rw [subgroupXPolynomial, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [mem_nonzero_toFinset]
      refine ⟨?_, fun h0 => by cases h0⟩
      show legendrePointEmbedding ι l (.some x y h) ∈ latticeImage
      rw [← hz]; exact (mem_lattice_subgroup_iff (ι l) L L' logHeight_add_le_add _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have hBetaZNotMem : β * z ∉ L.lattice := fun hm => hZNotMem2 ((mem_rescaled_lattice_iff L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := uniformization_eq_affine_of_off_lattice (ι l) L hKer (β * z) hBetaZNotMem
  have hspec := embed_descended_endomorphism ι l L hf β hβ hBetaAux7 (.some x y h)
  rw [← hz, scalar_endomorphism_uniformization, e2] at hspec
  have hForallInFinset : ∀ T ∈ (nonzeroSubgroupPoints_finite l (pulledBackLatticeSubgroup ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (pointX2 T) ≠ 0 := by
    rw [subgroupXPolynomial, eval_prod, Finset.prod_ne_zero_iff] at hNonzero
    intro T hT
    have := hNonzero T hT
    simpa using this
  have hLatticeEval := evalPair_shiftedX l (pulledBackLatticeSubgroup ι l L β hβ) x hForallInFinset
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hLatticeEval
  have hReprFirst := hLatticeEval.eval_and_deriv_eq.1
  obtain ⟨p, q, hq, hXSpec, hVSpec, -⟩ := hLatticeEval
  have hqNeZero : q ≠ 0 := by rintro rfl; simp at hq
  set betaImage := algebraicMultiplier ι L β hBetaAux7 with hAlgMapNeZero
  have hXFunctionEq : hLambdaR ι l L β hβ hBetaAux7 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (betaImage⁻¹ ^ 2) * (p + C (legendreA2Coeff l / 3) * q) - C (legendreA2Coeff l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [hLambdaR, hXSpec]
    have := algebraMap_ratFunc_ne_zero hqNeZero
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have hEvalDiv := eval_algebraMap_div (RingHom.id (AlgebraicClosure K)) x
    (C (betaImage⁻¹ ^ 2) * (p + C (legendreA2Coeff l / 3) * q) - C (legendreA2Coeff l / 3) * q) q hq
  rw [← hXFunctionEq] at hEvalDiv
  have hab : ((hLambdaR ι l L β hβ hBetaAux7).num * subgroupXPolynomial ι l L β hβ).eval x /
      ((hLambdaR ι l L β hβ hBetaAux7).denom * subgroupXPolynomial ι l L β hβ).eval x = betaImage⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (CyclicIsogenyBounds.V.translationSum l (pulledBackLatticeSubgroup ι l L β hβ)) + legendreA2Coeff l / 3) - legendreA2Coeff l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ hNonzero]
    have hEvalXFunction : RatFunc.eval (RingHom.id _) x (hLambdaR ι l L β hβ hBetaAux7) =
        (hLambdaR ι l L β hβ hBetaAux7).num.eval x / (hLambdaR ι l L β hβ hBetaAux7).denom.eval x := rfl
    rw [← hEvalXFunction, hEvalDiv, hReprFirst, hVSpec]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ latticeImage, uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) z ≠ CyclicIsogenyBounds.V.quarterMin (ι l) ℂ T := by
    intro T hT he
    rw [complex_base_change_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff (ι l) L L' logHeight_add_le_add T).mp hT
    have := (uniformization_eq_iff_sub_mem (ι l) L logHeight_add_le_add hKer z w).mp he
    exact hZNotMem2 (by have h3 := L'.lattice.add_mem (hLatticeLe this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, hUniformizedSpec⟩ := translate_point_formula (ι l) latticeImage (uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) z) hSC
  have hMappedRepresentation := evalPair_shiftedX (ι l) latticeImage (pointX2 (uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) z)) (fun T hT => (hUniformizedSpec T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hMappedRepresentation
  have hFirstComp := hMappedRepresentation.eval_and_deriv_eq.1
  have ha := (finite_subgroup_and_rational_x (ι l) L L' hf hLatticeLe).2 z hZNotMem2
  rw [← (uniformization_coords_off_lattice (ι l) L hKer z hZNotMemL).1, hFirstComp] at ha
  rw [(uniformization_coords_off_lattice (ι l) L hKer z hZNotMemL).1, hxz] at ha
  rw [subgroup_sum_eq_pullback_sum ι l L β hβ hLatticeMem3] at ha
  simp only [point_x_embedding, eval_derivative_map, legendre_cubic_eval_embedding] at ha
  have hScaledPoint : hxPowPos L (legendreA2Coeff (ι l)) (β * z) = ι (betaImage⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (CyclicIsogenyBounds.V.translationSum l (pulledBackLatticeSubgroup ι l L β hβ)) + legendreA2Coeff l / 3) - legendreA2Coeff l / 3) := by
    rw [hReprFirst]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [hAlgMapNeZero, embed_algebraic_multiplier ι L β hBetaAux7]
    have hAlphaCommutes : ι (legendreA2Coeff l) = legendreA2Coeff (ι l) := by simp [legendreA2Coeff]
    rw [hAlphaCommutes]
    simp only [hxPowPos]
    rw [weierstrass_p_mul_scalar L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - legendreA2Coeff (ι l) / 3) + legendreA2Coeff (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : descendedEndomorphism ι l L hf β hβ hBetaAux7 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change legendrePointEmbedding ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := legendre_point_embedding_some ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((hLambdaR ι l L β hβ hBetaAux7).num * subgroupXPolynomial ι l L β hβ).eval x /
        ((hLambdaR ι l L β hβ hBetaAux7).denom * subgroupXPolynomial ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, hScaledPoint, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem descended_endomorphism_non_scalar (hBetaNotInt : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, descendedEndomorphism ι l L hf β hβ hBetaAux7 P ≠ n • P := by
  obtain ⟨logHeight_add_le_add, hKer, hsurj⟩ := uniformization_add_ker_surjective (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (hBetaAux7 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have hNotBothZero : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact hBetaNotInt n (by linear_combination h)
    · exact first_period_ne_zero7 L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have hNotInLattice : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨hPeriodFirst, hPeriodSecond⟩ := period_int_multiples_eq_imp_zero L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply hNotBothZero
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have hPSmulZero : p • uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) w = 0 := by
    have := map_nsmul (uniformizationAddHom (ι l) L logHeight_add_le_add) p w
    simp only [uniformizationAddHom, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (hKer _).mpr L.ω₁_mem_lattice
  have hAddOrderNeZero : addOrderOf (uniformizationPoint2 L (legendreA2Coeff (ι l)) (legendreCurveAt (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, hPSmulZero⟩).addOrderOf_pos.ne'
  obtain ⟨witness, hPK⟩ := torsion_mem_embedding_range ι l _ hAddOrderNeZero
  refine ⟨witness, fun heq => hNotInLattice ?_⟩
  have h2 := congrArg (legendrePointEmbedding ι l) heq
  rw [embed_descended_endomorphism, hPK, map_zsmul, hPK, scalar_endomorphism_uniformization] at h2
  have h3 := map_zsmul (uniformizationAddHom (ι l) L logHeight_add_le_add) n w
  simp only [uniformizationAddHom, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, uniformization_eq_iff_sub_mem (ι l) L logHeight_add_le_add hKer] at h2
  rw [sub_mul]; exact h2

end FieldRepresentation

section WeierstrassInvariants

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem exists_frame_of_variable_change (l : AlgebraicClosure K)
    (ApproximableFamily : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (hScaleEq27 : ApproximableFamily • W.baseChange (AlgebraicClosure K) = legendreCurveAt l) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (ApproximableFamily.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := ApproximableFamily.u.ne_zero
  set r := ApproximableFamily.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ hScaleEq27
  have hB4Eq := congrArg WeierstrassCurve.b₄ hScaleEq27
  have E6 := congrArg WeierstrassCurve.b₆ hScaleEq27
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at hB4Eq
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have hB2Eq : (legendreCurveAt l).b₂ = 4 * legendreA2Coeff l := by simp [WeierstrassCurve.b₂, legendreCurveAt]
  have hBFour : (legendreCurveAt l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, legendreCurveAt]
  have hBSix : (legendreCurveAt l).b₆ = 0 := by simp [WeierstrassCurve.b₆, legendreCurveAt]
  rw [hB2Eq] at E2
  rw [hBFour] at hB4Eq
  rw [hBSix] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 hB4Eq E6
  rw [← hu, ← hr, ← hφ] at E2 hB4Eq E6
  have hB2Image : φ W.b₂ = 4 * legendreA2Coeff l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have hB4Image : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at hB4Eq; linear_combination hB4Eq
  have hB6Image : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [hB6Image, hB4Image, hB2Image]
    simp only [legendreA2Coeff]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have hRootsTwoTorsion : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 hNe19)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 hNe19)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hNeZero33))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr hNeZero33))
  refine ⟨⟨e, u, hRootsTwoTorsion, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem non_scalar_endomorphism_of_frame (fr : F.Frame W)
    (ψ : (legendreCurveAt fr.lam).toAffine.Point →+ (legendreCurveAt fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (hBNeZero : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (legendreCurveAt fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (legendreCurveAt fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : HasNonScalarRationalEndomorphism W := by
  obtain ⟨hns, logHeight_add_le_add, hbij⟩ := CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.point2 logHeight_add_le_add) hbij with he
  have hNonsingularAll : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.point2 (.some x y h) = _
    classical
    show (if h' : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (legendreCurveAt fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.logDeriv2 ≠ 0 := by
    rw [F.Frame.logDeriv2]; exact CyclicIsogenyBounds.C.CoordinateMaps2.root_one_sub_zero_ne_zero fr
  set σ : (AlgebraicClosure K)[X] := C fr.logDeriv2⁻¹ * (X - C (fr.e 0)) with hσ
  have hEvalEqX : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.logDeriv2 * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact hBNeZero h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, hEvalEqX] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have hEquivApply : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hNonsingularAll, hψ, hQ]
      rw [hφ]
      rcases hQEq11 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [hQEq11] at hEquivApply
        change e 0 = _ at hEquivApply
        rw [map_zero] at hEquivApply
        cases hEquivApply
      · rw [hQEq11, hNonsingularAll] at hEquivApply
        simp only [Point.some.injEq] at hEquivApply
        have hx0 : x₀ = (C fr.logDeriv2 * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, hEvalEqX]
          have hXZeroExpand : x₀ = fr.logDeriv2 * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [hXZeroExpand, hEquivApply.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end WeierstrassInvariants

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

theorem non_scalar_of_lattice_multiplier : CyclicIsogenyBounds.PeriodMethod.U.IsogenyStatement := by
  intro K _ _ W _ l hCurveStd ι L hf β hBetaAux7 hBetaNotInt
  obtain ⟨ApproximableFamily, hScaleEq27⟩ := hCurveStd
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective (ι l) L hf
  obtain ⟨hNe19, hNeZero33⟩ := ne_zero_and_ne_one2 (ι l) L logHeight_add_le_add hKer
  have hLNeZero : l ≠ 0 := fun h => hNe19 (by rw [h, map_zero])
  have hLNeOne : l ≠ 1 := fun h => hNeZero33 (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := exists_frame_of_variable_change W l ApproximableFamily hScaleEq27 hLNeZero hLNeOne
  subst hfr
  have hβ : β ≠ 0 := by have := hBetaNotInt 0; simpa using this
  have := pulled_back_subgroup_finite ι fr.lam L hf β hβ hBetaAux7
  refine non_scalar_endomorphism_of_frame W fr (descendedEndomorphism ι fr.lam L hf β hβ hBetaAux7)
    (descended_endomorphism_non_scalar ι fr.lam L hf β hβ hBetaAux7 hBetaNotInt)
    ((hLambdaR ι fr.lam L β hβ hBetaAux7).num * subgroupXPolynomial ι fr.lam L β hβ)
    ((hLambdaR ι fr.lam L β hβ hBetaAux7).denom * subgroupXPolynomial ι fr.lam L β hβ) ?_
    (descended_endomorphism_x_formula ι fr.lam L hf β hβ hBetaAux7)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end CyclicIsogenyBounds.PeriodMethod
