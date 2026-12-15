/- Reading edition
Studies the jet energy of a saturated family along shifted filtrations. Proves
translation, constant-family, monotonicity, coordinate-change and Frobenius pullback
formulas, and bounds the growth rate by the total mass.
-/

module

public import P.Auxiliary.L.LocalPairingsFromShiftedJets
public import P.Auxiliary.C.ChartInvarianceAndFrobeniusPullback

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem coordinateFiltration_interpolate {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interp (coordinateFiltration x) (coordinateFiltration y) t = coordinateFiltration fun j => interp (x j) (y j) t := by
  simp only [geodesic_eq_smul_box _ _ ht, smul_coordinateFiltration, box_coordinateFiltration]

theorem shiftedJet_translate (z : M.F) (a : ℝ) (q : ℕ) : shiftedJetFiltration (z.translate2 a) q =
    (shiftedJetFiltration z q).translate2 a := by
  ext1
  funext b
  simp only [Filtration2.step_translate, shiftedJetFiltration_step, sub_right_comm]

namespace SaturatedFamily
variable (𝔟 otherFamily2 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem jetEnergy_translate (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.jetPairing g (z.translate2 a) q = 𝔟.jetPairing g z q + a * 𝔟.growthRate * q := by
  rw [jetPairing, jetPairing, shiftedJet_translate, Filtration2.inner_translate_left, Filtration2.degree_indicator,
      FiniteRankModel.val_eq_dim, 𝔟.val_jet hg]
  ring

theorem jetEnergy_const (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).jetPairing g z q = pairing2 (Filtration2.indicator2 S) z * q := by
  rw [jetPairing, jet_const S hg, boolIndicator_sigmaTensor, shiftedJetFiltration, shiftedJetFiltration,
      inner_coordinateFiltration, inner_coordinateFiltration, ← Finset.sum_sub_distrib]
  simp [Filtration2.inner_translate_left, inner_comm z, mul_comm]

theorem jetProfile_mono (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.jetProfile g q z a ≤ 𝔟.jetProfile g q z' a :=
  FiniteRankModel.dim_strictMono.monotone (inf_le_inf_left _ (sigmaTensor_mono fun _ => h _))

theorem jetEnergy_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.jetPairing g z q ≤ 𝔟.jetPairing g z' q := by
  rw [← sub_nonneg, jetPairing_sub_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.jetProfile_mono q h a)

theorem jetEnergy_sub_le_of_le (hFamily14 : otherFamily2 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    otherFamily2.jetPairing g z' q - otherFamily2.jetPairing g z q ≤ 𝔟.jetPairing g z' q - 𝔟.jetPairing g z q := by
  rw [jetPairing_sub_eq_integral, jetPairing_sub_eq_integral]
  refine integral_mono (otherFamily2.integrable_jetProfile_sub g q z' z) (𝔟.integrable_jetProfile_sub g q z' z) fun a => ?_
  have le := ValuedLattice.rel_mono_left (inf_le_inf_left (𝔟.jets g q) ((sigmaTensor_mono fun _ => h _ :
    (shiftedJetFiltration z q).step a ≤ (shiftedJetFiltration z' q).step a))) (otherFamily2.jets g q)
  simp only [ValuedLattice.rel, inf_right_comm _ _ (otherFamily2.jets g q), inf_eq_right.2 (jets_mono hFamily14 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem jetEnergy_eq_of_first_row_proportional {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.jetPairing g' z q = 𝔟.jetPairing g z q := by
  have step : ∀ (y : M.F) b, 𝔟.jetProfile g' q y b = 𝔟.jetProfile g q y b := fun y b =>
    𝔟.chartValue_eq_of_row_smul hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [jetPairing_eq_integral, step]

theorem jetEnergy_map_of_dim_preserving {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).jetPairing g (FiniteRankModel.mapFiltration φ hφ z) q = 𝔟.jetPairing g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).jetProfile g q (FiniteRankModel.mapFiltration φ hφ y) b = 𝔟.jetProfile g q y b := fun y b =>
    𝔟.chartValue_map_of_preservesDim φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = FiniteRankModel.mapFiltration φ hφ 0 := (Filtration2.map_const2 _ _ _ 0).symm
  simp only [jetPairing_eq_integral, zero, step]

theorem jetProfile_pull_frobenius (Λ : FrobeniusData K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).jetProfile (chartMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [jetProfile, chartValue_pull_eq_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem jetEnergy_pull_frobenius (Λ : FrobeniusData K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).jetPairing (chartMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.jetPairing (chartMatrix (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_jetProfile_sub (chartMatrix (Λ.up 1 s)) m z 0
  rw [jetPairing_eq_integral, ← MetricCone.smul_zero2 (X := M.F) (Λ.q : ℝ≥0)]
  simp only [jetProfile_pull_frobenius, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m z a - 𝔟.jetProfile (chartMatrix (Λ.up 1 s)) m 0 a,
    ← jetPairing_eq_integral]
  simp

theorem localPairing_eq_add_of_jetEnergy {N : FiniteRankModel.{0} K} {𝔠 : SaturatedFamily N} {g' : Matrix (Fin 2)
    (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.jetPairing g' z' q = 𝔟.jetPairing g z q + m * q) :
    𝔠.localPairing g' z' = 𝔟.localPairing g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_jetPairing_div hg' z') (((𝔟.tendsto_jetPairing_div hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem growthRate_le_mass : 𝔟.growthRate ≤ M.mass2 := by
  rw [← 𝔟.dim_eval_eq_growthRate (p := (1, 0)) (by simp)]
  exact FiniteRankModel.dim_strictMono.monotone le_top

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
