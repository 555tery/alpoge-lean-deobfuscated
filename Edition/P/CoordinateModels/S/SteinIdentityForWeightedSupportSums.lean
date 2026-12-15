/- Reading edition
Combines first and second moment identities with replicated representations to obtain a
vanishing Stein error bound and an exact integration identity for weighted support sums.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportMomentRecursion
public import P.Auxiliary.G.GaussianSteinIdentityAndErrorBounds
import all P.PrimeCoordinates.W.WeightedSupportMomentRecursion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α))
  {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Filtration2.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.fibre_interp_indicator_eq_box_add (γ α) (E α)))
include rep

private theorem integral_coord_mul_remainder_eq_zero (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurable F) : ∫ ω,
    X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have hIndepExceptJ := hE.reindex3 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.fixed_weighted_support_sum (fun i : {i // i ≠ j} => hγ i) hIndepExceptJ
  have hSupportAtJ := D.gram_weighted_support_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.integral_weighted_rep_mul_eq_zero (hγ j) (hE.one2 j) hIndepExceptJ.1 fix fix hSupportAtJ hSupportAtJ (rep j)
      (D.rep_sum_except rep j)
    (D.rep_sum_except rep j) (hF.measurable_coe_real.comp measurable_fst)
    (hF.integrable_mul_comp (D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).integrable2
        (D.has_all_moments_sum_except hγ hE rep j).measurable_coe_real)

private theorem integral_sq_mul_remainder (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurable F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      norm2 (D.fibre_interp_indicator_eq_box_add (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.has_all_moments_sum_except hγ hE rep j).measurable_coe_real
  exact Filtration2.Flat.integral_sq_mul_of_constant_tail_ratio (rep j) (D.rep_sum_except rep j) (fun a =>
      D.weighted_tail_eq_val_mul_sq_norm (fun i : {i // i ≠ j} => hγ i)
    (hE.reindex3 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.measurable_coe_real
    (hF.integrable_mul_comp ((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j)
        (rep j)).pow 2).integrable2 others) (hF.integrable2 others)

private theorem stein_error_le_moments (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, norm2 (D.fibre_interp_indicator_eq_box_add (γ j) (E j)) ^ 2) * ∫ ω,
        f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.fibre_interp_indicator_eq_box_add (γ j) (E j)).extendedGroupLaw +
        norm2 (D.fibre_interp_indicator_eq_box_add (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.fibre_interp_indicator_eq_box_add (γ j)
            (E j)).extendedGroupLaw) := by
  simp only [fun j => Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.val_sum_le_log_card (fun α => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_coord_mul_remainder_eq_zero D hγ hE rep j h.bdd) fun j =>
        integral_sq_mul_remainder D hγ hE rep hp j h.derivativeRegularity
end Flat

private theorem exists_flat_normalized_sum_representation {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ,
    Fin q) → SampleDomain → ZMod p)
    (_ : Uniform2 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : Filtration2.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.fibre_interp_indicator_eq_box_add (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.weightedSupportSum γ E).extendedGroupLaw = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', hRenamed⟩ := exists_nondegenerate_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hRenamed
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_flat_coordinate_representation hRenamed id (fun j => γ j.1) fun j => hγ j.1
  have left : FiniteRankModel.mapFiltration φ hφ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.weightedSupportSum γ E := by
    rw [map_filtration_box_sum]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FiniteRankModel.mapFiltration ψ hψ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_filtration_box_sum]
    refine rep_finset_box_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.weighted_support_comp_even_power (hγ α) (hRenamed.one2 _) hq, ← root]
    exact Φ.smul _ (rep_finset_box_sum _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hRenamed, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, isoTransfer_preserves_total, ← isoTransfer_preserves_total ψ hψ, Filtration2.Flat.integral_law_eq_integral_comp right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem stein_error_le_scaled_moments (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.weightedSupportSum γ E).extendedGroupLaw - (∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α)
        (E α)) ^ 2) * ∫ s, f' s ∂(D.weightedSupportSum γ E).extendedGroupLaw| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw +
        norm2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.fibre_interp_indicator_eq_box_add (γ α)
            (E α)).extendedGroupLaw)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hRenamed, ν, _, Φ, rep, law⟩ := exists_flat_normalized_sum_representation D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have huPos : 0 < u := by rw [hu]; positivity
  have huSqMul : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have hExtendedLawEq : ∀ j : Σ _ : σ, Fin q, (D.fibre_interp_indicator_eq_box_add (γ j.1) (E' j)).extendedGroupLaw =
      (D.fibre_interp_indicator_eq_box_add (γ j.1) (E j.1)).extendedGroupLaw := fun j =>
    D.weighted_support_law_eq hγ j.1 (hRenamed.one2 j) (hE.one2 j.1)
  have hSumSigma : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := stein_error_le_moments D (fun j => hγ j.1) hRenamed rep hp (h.scale_transfer_props u)
  simp only [Filtration2.norm_sq_eq_integral_sq, hExtendedLawEq] at main
  rw [hSumSigma fun α => ∫ a, a ^ 2 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw,
      hSumSigma fun α => ∫ t, |t| ^ 3 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw +
    (∫ a, a ^ 2 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) * ∫ t,
        |t| ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.measurable_coe_real), law _ h.derivativeRegularity.measurable_coe_real, ← hu]
  simp only [Filtration2.norm_sq_eq_integral_sq, mul_assoc u, integral_const_mul]
  have hScaled := mul_le_mul_of_nonneg_left main huPos.le
  rw [← abs_of_pos huPos, ← abs_mul, abs_of_pos huPos] at hScaled
  convert hScaled using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) * ∫ ω,
        f' (u * ∑ j, ω j) ∂ν) * huSqMul
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw +
      (∫ a, a ^ 2 ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw) * ∫ t,
          |t| ∂(D.fibre_interp_indicator_eq_box_add (γ α) (E α)).extendedGroupLaw)) * huSqMul

theorem weightedSupportSum_stein_identity (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) :
    ∫ s, s * f s ∂(D.weightedSupportSum γ E).extendedGroupLaw = (∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α)
        (E α)) ^ 2) * ∫ s, f' s ∂(D.weightedSupportSum γ E).extendedGroupLaw := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (stein_error_le_scaled_moments D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end AuxiliaryTheory.CoordinateModels
