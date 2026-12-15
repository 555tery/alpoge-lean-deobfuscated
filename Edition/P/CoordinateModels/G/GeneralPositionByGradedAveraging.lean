/- Reading edition
Combines graded dimension sums, index counts, and kernel bounds to select a leading
coefficient space satisfying the mass and kernel estimates for general position.
-/

module

public import P.CoordinateModels.K.KernelBoundsForGradedWittOperators
import P.CoordinateModels.C.CubeBandDimensionEstimates
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem AffineWeightedSystem.leadingCoeffSpace_le_intStep (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ) {a : WittPolynomials.WittMultiIndex dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.sizeCeiling) :
    size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) ≤ size2 (S.leadingCoefficientSpace (t + a)) := by
  have rank := dim_eq_endo_add_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.leadingCoefficientSpace t)
  have image := dim_mono ((S.mu_monomial_has_shift a).leadingCoefficientSpace t)
  have kernel := dim_mono (inf_le_inf_left (S.leadingCoefficientSpace t) (S.mu_monomial_kernel_le_top_kernel h))
  linarith

namespace GradedAveraging
variable (S : AffineWeightedSystem dep)

private theorem dim_le_of_adjacent_graded_families {t t' : WittPolynomials.CoordIndex dep → ℕ} (ht : t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ gradedFamily (clippedFloor S) (3 * S.P.Δ) S.P.Δ) : size2 (S.leadingCoefficientSpace t) - size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) ≤ size2 (S.leadingCoefficientSpace t') := by
  rw [quotient_mem_graded_family_iff (one_le_level_weight S)] at ht ht'
  have pos : ∀ β, 0 < clippedFloor S β := fun β => one_pos.trans_le (one_le_level_weight S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.leadingCoeffSpace_le_intStep t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.sizeCeiling * clippedFloor S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.sizeCeiling := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem sum_dim_leadingCoeffSpace (a : ℝ) :
    ∑ t ∈ gradedFamily (clippedFloor S) a S.P.Δ, size2 (S.leadingCoefficientSpace t) = size2 (S.m.a.G.sub2 (layerBand S a)) := by
  simpa only [top_inf_eq] using (dim_inf_band_eq_sum (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem sum_dim_leadingCoeff_inf_kernel_le : ∑ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ, size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) ≤
    5 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep)) := by
  simp only [inf_comm _ S.monomialActionKernel]
  rw [← dim_inf_band_eq_sum S.kernel_graded_of_intertwining]
  refine le_trans (dim_mono (inf_le_inf_left _ (S.m.a.G.sub_mono_on_support ?_))) S.kernel
  intro d hd _ β
  linarith [(relative_gain_bounds_of_mem_band hd β).2, hundred_delta_le_N S, S.eight_le_delta, show S.P.N ≤ S.sizeCeiling from Nat.le_ceil _]

private theorem card_graded_family_le {a : ℝ} (ha : 0 ≤ a) : (gradedFamily (clippedFloor S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale := by
  refine (card_box_le (one_le_level_weight S) ha (by linarith [S.eight_le_delta])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le_of_small (by linarith [S.eight_le_delta]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.hundred_le_lam]) (by linarith [hundred_card_eps_add_le_one S, card_mul_epsilon_nonneg S, S.ok.ε_pos])) S.degreeScale_pos.le

private theorem le_card_graded_family {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale ≤
      (gradedFamily (clippedFloor S) a S.P.Δ).card := by
  refine le_trans ?_ (le_card_box (one_le_level_weight S) ha (by linarith [S.eight_le_delta]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_mul_pow_le_sub_pow _ (by linarith [S.eight_le_delta]) (by linarith [epsilon_le_one_div_hundred S])
    (by linarith [S.ok.hundred_le_lam])) S.degreeScale_pos.le

private theorem exists_good_leadingCoeffSpace {η : ℝ} (hη : η = (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) :
    ∃ t ∈ gradedFamily (clippedFloor S) (2 * S.P.Δ) S.P.Δ, |size2 (S.leadingCoefficientSpace t) - S.P.r / S.degreeScale| ≤ 5 * η * (S.P.r / S.degreeScale) ∧
      size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel) ≤ 5 * η * (S.P.r / S.degreeScale) := by
  have hΔ := S.eight_le_delta
  have hN := hundred_delta_le_N S
  have hb := hundred_card_eps_add_le_one S
  have hb₀ := card_mul_epsilon_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale := mul_pos (pow_pos (by linarith) _) S.degreeScale_pos
  have total : S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale * (S.P.r / S.degreeScale) =
      S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) := by field_simp [S.degreeScale_pos.ne']
  have up : 1 + 2 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittPolynomials.CoordIndex dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittPolynomials.CoordIndex dep) * S.degreeScale) ≤ (gradedFamily (clippedFloor S) a S.P.Δ).card :=
    fun a ha => by linarith [le_card_graded_family S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine exists_close_with_small_error (T₂ := gradedFamily (clippedFloor S) (3 * S.P.Δ) S.P.Δ) (m := fun t => size2 (S.leadingCoefficientSpace t))
    (k := fun t => size2 (S.leadingCoefficientSpace t ⊓ S.monomialActionKernel)) hV (div_pos S.ok.r_pos S.degreeScale_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => dim_nonneg _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => dim_le_of_adjacent_graded_families S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_graded_family_le S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_dim_leadingCoeffSpace, hη]
    exact le_dim_band le_rfl (by linarith)
  · rw [total, sum_dim_leadingCoeffSpace, hη]
    exact dim_band_le (by linarith) (by linarith)
  · rw [total]
    refine (sum_dim_leadingCoeff_inf_kernel_le S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end GradedAveraging

theorem exists_good_degree_block_for_small_epsilon (dep : ι → ℕ) : UniformForSmallEpsilon dep fun S C => ∃ t, S.GoodDegreeBlock t C := by
  refine ⟨5 * (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := GradedAveraging.exists_good_leadingCoeffSpace S rfl
  rw [GradedAveraging.quotient_mem_graded_family_iff (GradedAveraging.one_le_level_weight S)] at ht
  have back : S.degreeScale * (S.P.r / S.degreeScale) = S.P.r := mul_div_cancel₀ _ S.degreeScale_pos.ne'
  have bound : S.degreeScale * (5 * ((13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε) * (S.P.r / S.degreeScale)) =
      5 * (13 * Fintype.card (WittPolynomials.CoordIndex dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.degreeScale_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.degreeScale_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.degreeScale_pos.le).trans_eq bound

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
