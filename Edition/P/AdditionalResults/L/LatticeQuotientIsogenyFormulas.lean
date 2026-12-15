/- Reading edition
Combines uniformization, translated coordinate sums, and period basis calculations to
identify the quotient curve polynomial and relate subgroup size to the absolute
determinant.
-/

import Mathlib
import P.AdditionalResults.U.UniformizationLatticeCosetSums
import P.AdditionalResults.P.PeriodMatrixPrimitivityAndIntegrality
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw
import P.AdditionalResults.S.ShiftedXCubicIdentityProof

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

theorem uniformization_add_ker_surjective (l : ℂ) (L : PeriodPair) (hf : ad_cube_zero_real_cast L (legendreA2Coeff l) = f l) :
    (∀ a b : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (a + b) = uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) a + uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) b) ∧
      (∀ z : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l)) := by
  have h := CyclicIsogenyBounds.PeriodMethod.uniformization_group_properties L (legendreA2Coeff l)
  rw [shifted_curve_eq_legendre_curve L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem overlattice_x_eq_translate_sum (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (a + b) =
      uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) a + uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z = 0 ↔ z ∈ L.lattice) (hLatticeLe : L.lattice ≤ L'.lattice)
    [Finite (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - legendreA2Coeff l / 3 =
      pointX2 (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) + ∑ T ∈ (nonzeroSubgroupPoints_finite l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))).toFinset,
        (pointX2 (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z + T) - pointX2 T) := by
  set C := latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l) with hC
  set S := uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z with hS
  have hfin : (C : Set (legendreCurveAt l).toAffine.Point).Finite := Set.toFinite _
  have hzNotMem4 : z ∉ L.lattice := fun h => hz (hLatticeLe h)
  have key := has_sum_eq_sum_lattice_cosets l L L' logHeight_add_le_add hKer hLatticeLe hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [translated_weierstrass_p_tsum L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_eq_zero_add_sum l C] at key
  obtain ⟨hRepSpec, hZeroSpec3⟩ := rep_mem_and_uniformization_eq l L L' logHeight_add_le_add 0 C.zero_mem
  have hRepZeroMem : rep l L L' 0 ∈ L.lattice := (hKer _).mp hZeroSpec3
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, hRepZeroMem⟩,
    PeriodPair.weierstrassP_coe L ⟨_, hRepZeroMem⟩, sub_zero] at key
  have hTermEq8 : ∀ T ∈ (nonzeroSubgroupPoints_finite l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        pointX2 (S - T) - pointX2 T := by
    intro T hT
    rw [mem_nonzero_toFinset] at hT
    obtain ⟨hm, hψ⟩ := rep_mem_and_uniformization_eq l L L' logHeight_add_le_add T hT.1
    have hRepTNotMem : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (hKer _).mpr h)
    have hNotMem40 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hLatticeLe h) hm; rwa [sub_add_cancel] at this)
    have e1 := (uniformization_coords_off_lattice l L hKer _ hNotMem40).1
    have e2 := (uniformization_coords_off_lattice l L hKer _ hRepTNotMem).1
    rw [sub_mem_lattice2 l L logHeight_add_le_add, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [hxPowPos]
    ring
  rw [Finset.sum_congr rfl hTermEq8] at key
  have hS' := (uniformization_coords_off_lattice l L hKer z hzNotMem4).1
  have hr := sum_neg_reindex l C (fun T => pointX2 (S + T) - pointX2 T)
  simp only [xCoord_neg, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [hxPowPos]
  ring

theorem overlattice_y_eq_translate_sum (logHeight_add_le_add : ∀ a b : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) (a + b) =
      uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) a + uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) b)
    (hKer : ∀ z : ℂ, uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z = 0 ↔ z ∈ L.lattice) (hLatticeLe : L.lattice ≤ L'.lattice)
    [Finite (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    weierstrassY2 L' z = ∑ᶠ T ∈ (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l) : Set (legendreCurveAt l).toAffine.Point),
      CyclicIsogenyBounds.V.hInvLogMulLe (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z + T) := by
  set C := latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l) with hC
  set S := uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z with hS
  have hfin : (C : Set (legendreCurveAt l).toAffine.Point).Finite := Set.toFinite _
  have key := has_sum_eq_sum_lattice_cosets l L L' logHeight_add_le_add hKer hLatticeLe hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [translated_deriv_weierstrass_p_tsum L] at key
  have hTermEq8 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = CyclicIsogenyBounds.V.hInvLogMulLe (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := rep_mem_and_uniformization_eq l L L' logHeight_add_le_add T hT
    have hNotMem40 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hLatticeLe h) hm; rwa [sub_add_cancel] at this)
    have e1 := (uniformization_coords_off_lattice l L hKer _ hNotMem40).2
    rw [sub_mem_lattice2 l L logHeight_add_le_add, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, CyclicIsogenyBounds.V.hInvLogMulLe (S + -T) = ∑ T ∈ hfin.toFinset, CyclicIsogenyBounds.V.hInvLogMulLe (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl hTermEq8,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

theorem finite_subgroup_and_rational_x : CyclicIsogenyBounds.PeriodMethod.U.FiniteKernelAndQuotientXFormula := by
  intro l L L' hf hLatticeLe
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective l L hf
  obtain ⟨hNe19, hNeZero33⟩ := ne_zero_and_ne_one2 l L logHeight_add_le_add hKer
  have := finite_lattice_subgroup l L L' logHeight_add_le_add hKer hLatticeLe
  refine ⟨inferInstance, fun z hz => ?_⟩
  have hzNotMem4 : z ∉ L.lattice := fun h => hz (hLatticeLe h)
  have hSC : ∀ T ∈ latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l), uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z ≠ CyclicIsogenyBounds.V.quarterMin l ℂ T := by
    intro T hT he
    rw [complex_base_change_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
    have := (uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hLatticeLe this) hw; rwa [sub_add_cancel] at h2)
  have h1 := CyclicIsogenyBounds.V.shiftedX_translation_sum_proof ℂ l hNe19 hNeZero33 (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) ℂ
    (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) hSC
  simp only [complex_base_change_point_eq_self, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (CyclicIsogenyBounds.V.ShiftedXTranslationSums.nonzeroSubgroupPoints_finite l _)] at h1
  rw [overlattice_x_eq_translate_sum l L L' logHeight_add_le_add hKer hLatticeLe z hz, ← (uniformization_coords_off_lattice l L hKer z hzNotMem4).1]
  exact h1.symm

theorem overlattice_y_rational_formula : CyclicIsogenyBounds.PeriodMethod.U.QuotientYDerivativeFormula := by
  intro l L L' hf hLatticeLe z hz
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective l L hf
  obtain ⟨hNe19, hNeZero33⟩ := ne_zero_and_ne_one2 l L logHeight_add_le_add hKer
  have := finite_lattice_subgroup l L L' logHeight_add_le_add hKer hLatticeLe
  have hzNotMem4 : z ∉ L.lattice := fun h => hz (hLatticeLe h)
  have hSC : ∀ T ∈ latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l), uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z ≠ CyclicIsogenyBounds.V.quarterMin l ℂ T := by
    intro T hT he
    rw [complex_base_change_point_eq_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
    have := (uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hLatticeLe this) hw; rwa [sub_add_cancel] at h2)
  have h1 := CyclicIsogenyBounds.V.shiftedX_derivative_translation_sum_proof ℂ l hNe19 hNeZero33 (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) ℂ
    (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) hSC
  simp only [complex_base_change_point_eq_self, Algebra.algebraMap_self] at h1
  rw [overlattice_y_eq_translate_sum l L L' logHeight_add_le_add hKer hLatticeLe z hz, ← (uniformization_coords_off_lattice l L hKer z hzNotMem4).1,
    ← (uniformization_coords_off_lattice l L hKer z hzNotMem4).2]
  exact h1.symm

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.V.ShiftedXTranslationSums

noncomputable section

theorem weierstrassY_sq_eq_cubic_eval (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    weierstrassY2 L z ^ 2 = (ad_cube_zero_real_cast L c).eval (hxPowPos L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [weierstrassY2, hxPowPos, ad_cube_zero_real_cast, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem quotient_cubic_eval_identity (l : ℂ) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1) (sameValueAt : AddSubgroup (legendreCurveAt l).toAffine.Point)
    [Finite sameValueAt] (a v w : ℂ) (h : IsQuotientDerivEval (RingHom.id ℂ) a (CyclicIsogenyBounds.V.translationSum l sameValueAt) v w) :
    (f l).eval a * w ^ 2 = (g l sameValueAt).eval v := by
  obtain ⟨p, q, hq, hz, hWitness, hw⟩ := h
  have hqNeZero : q ≠ 0 := by rintro rfl; simp at hq
  have H := CyclicIsogenyBounds.V.shiftedX_cubic_identity_proof ℂ l hNe19 hNeZero33 sameValueAt
  rw [hz, derivative_div p q hqNeZero] at H
  have hqa := algebraMap_ratFunc_ne_zero hqNeZero
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (legendreA2Coeff l) * p ^ 2 * q + C (l - 5 * subgroupDerivativeSum l sameValueAt) * p * q ^ 2 +
        C (-4 * legendreA2Coeff l * subgroupDerivativeSum l sameValueAt - 7 * subgroupCubicMoment l sameValueAt) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (algebraMap_ratFunc_injective H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq hWitness hw
  rw [hWitness, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent CyclicIsogenyBounds.V.ShiftedXTranslationSums

theorem overlattice_cubic_eq_quotient : CyclicIsogenyBounds.PeriodMethod.U.QuotientCubicIdentity := by
  intro l L L' hf hLatticeLe
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective l L hf
  obtain ⟨hNe19, hNeZero33⟩ := ne_zero_and_ne_one2 l L logHeight_add_le_add hKer
  have := finite_lattice_subgroup l L L' logHeight_add_le_add hKer hLatticeLe
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (ad_cube_zero_real_cast L' (legendreA2Coeff l)).eval (hxPowPos L' (legendreA2Coeff l) z) = (g l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l))).eval (hxPowPos L' (legendreA2Coeff l) z) := by
    intro z hz
    have hzNotMem4 : z ∉ L.lattice := fun h => hz (hLatticeLe h)
    have hSC : ∀ T ∈ latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l), uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z ≠ CyclicIsogenyBounds.V.quarterMin l ℂ T := by
      intro T hT he
      rw [complex_base_change_point_eq_self] at he
      obtain ⟨w, hw, rfl⟩ := (mem_lattice_subgroup_iff l L L' logHeight_add_le_add T).mp hT
      have := (uniformization_eq_iff_sub_mem l L logHeight_add_le_add hKer z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (hLatticeLe this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, hSCResult⟩ := translate_point_formula l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z) hSC
    have hrep := evalPair_shiftedX l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) (pointX2 (uniformizationPoint2 L (legendreA2Coeff l) (legendreCurveAt l) z))
      (fun T hT => (hSCResult T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have hWitness := quotient_cubic_eval_identity l hNe19 hNeZero33 _ _ _ _ hrep
    have ev := hrep.eval_and_deriv_eq
    have ha := (finite_subgroup_and_rational_x l L L' hf hLatticeLe).2 z hz
    have hb := overlattice_y_rational_formula l L L' hf hLatticeLe z hz
    rw [← (uniformization_coords_off_lattice l L hKer z hzNotMem4).1, ev.1] at ha
    rw [← (uniformization_coords_off_lattice l L hKer z hzNotMem4).1, ev.2] at hb
    have hy := weierstrassY_sq_eq_cubic_eval L (legendreA2Coeff l) z hzNotMem4
    rw [hf, ← (uniformization_coords_off_lattice l L hKer z hzNotMem4).1] at hy
    rw [← weierstrassY_sq_eq_cubic_eval L' (legendreA2Coeff l) z hz, show hxPowPos L' (legendreA2Coeff l) z = PeriodPair.weierstrassP L' z - legendreA2Coeff l / 3 from rfl,
      ha, hb, mul_pow, hy, hWitness]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := CyclicIsogenyBounds.PeriodMethod.weierstrass_p_surjective_off_lattice L' (t + legendreA2Coeff l / 3)
  have e : hxPowPos L' (legendreA2Coeff l) z = t := by simp only [hxPowPos, hzt]; ring
  rw [← e]
  exact key z hz

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

def periodIntBasis (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem period_int_basis_apply (L : PeriodPair) (i : Fin 2) : ((periodIntBasis L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem period_int_basis_repr (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (periodIntBasis L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • periodIntBasis L 0 + b • periodIntBasis L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, period_int_basis_apply, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem lattice_subgroup_size_eq_nat_abs_det (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : ad_cube_zero_real_cast L (legendreA2Coeff l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    CyclicIsogenyBounds.legendreSubgroupCard l (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) = M.det.natAbs := by
  obtain ⟨logHeight_add_le_add, hKer, -⟩ := uniformization_add_ker_surjective l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have hLatticeLe : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (legendreCurveAt l).toAffine.Point :=
    (uniformizationAddHom l L logHeight_add_le_add).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l) = φ.range := by
    rw [lattice_subgroup_eq_map l L L' logHeight_add_le_add, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hKerEq : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, uniformizationAddHom, AddMonoidHom.mk'_apply, hKer]
    rfl
  show Nat.card (latticeImageSubgroup L L' (legendreA2Coeff l) (legendreCurveAt l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hKerEq]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => hLatticeLe hx) (periodIntBasis L) (periodIntBasis L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((periodIntBasis L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hLatticeLe (periodIntBasis L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [period_int_basis_apply]; simp [h0])
  have v1 : (⟨((periodIntBasis L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hLatticeLe (periodIntBasis L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [period_int_basis_apply]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [period_int_basis_repr, period_int_basis_repr]
  simp
  ring

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

theorem subgroup_size_determinant_formula : CyclicIsogenyBounds.PeriodMethod.U.SubgroupSizeEqualsAbsDet := by
  intro l L L' M hf h0 h1
  exact LatticeEndomorphismDescent.lattice_subgroup_size_eq_nat_abs_det l L L' M hf h0 h1

theorem lattice_quotient_isogeny_formulas : CyclicIsogenyBounds.PeriodMethod.U.AllStatements :=
  ⟨finite_subgroup_and_rational_x, overlattice_y_rational_formula, overlattice_cubic_eq_quotient, subgroup_size_determinant_formula, period_matrix_primitivity⟩

end CyclicIsogenyBounds.PeriodMethod
