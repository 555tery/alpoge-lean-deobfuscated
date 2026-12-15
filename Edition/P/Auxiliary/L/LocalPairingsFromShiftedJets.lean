/- Reading edition
Expresses shifted jet pairings as integrals, derives an eventual recurrence for bounded
filtrations, and proves convergence of normalized pairings and a Lipschitz bound for their
limit.
-/

module

public import P.Auxiliary.J.JetIntersectionDimensionRecurrences
public import P.Auxiliary.F.FiltrationInnerProductLayerCake
public import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem integral_shift_above_cutoff {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_div_of_eventual_increment {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem exists_limit_of_uniform_approx {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, hLimSpec⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (hLimSpec q)
  have h₂ := abs_le.1 (hLimSpec N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem dist_coordinateFiltration_sq (x y : J → M.F) : dist (coordinateFiltration x) (coordinateFiltration y) ^ 2 =
    ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_norm_sq_sub_inner, ← inner_self, inner_coordinateFiltration, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]

theorem boolIndicator_sigmaTensor (S : J → M.Sub Unit) : Filtration2.indicator2 (productSub S) =
    coordinateFiltration fun j => Filtration2.indicator2 (S j) := by
  ext1
  funext a
  change _ = productSub fun j => (Filtration2.indicator2 (S j)).step a
  simp only [Filtration2.step_indicator]
  split_ifs
  exacts [sigmaTensor_top.symm, rfl, sigmaTensor_bot.symm]
end

theorem shiftedJetFiltration_step (z : M.F) (q : ℕ) (a : ℝ) : (shiftedJetFiltration z q).step a =
    productSub fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_shiftedJetFiltration (z z' : M.F) (q : ℕ) : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) =
    √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, shiftedJetFiltration, shiftedJetFiltration, dist_coordinateFiltration_sq]
  simp [Filtration2.dist_translate_translate]

theorem bounded_of_integerStep {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : z.SupportedIn R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def jetPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  pairing2 (shiftedJetFiltration z q) (Filtration2.indicator2 (𝔟.jets g q)) - pairing2 (shiftedJetFiltration (0 :
      M.F) q) (Filtration2.indicator2 (𝔟.jets g q))

def jetProfile (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.jetIntersectionDim g q fun i => z.step (a - i)

theorem integrable_jetProfile_sub (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.jetProfile g q z a - 𝔟.jetProfile g q z' a := by
  have := (Filtration2.integrable_centered_val_inf_step (𝔟.jets g q) (shiftedJetFiltration z q)).sub
    (Filtration2.integrable_centered_val_inf_step (𝔟.jets g q) (shiftedJetFiltration z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem jetPairing_sub_eq_integral (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.jetPairing g z q - 𝔟.jetPairing g z' q = ∫ a, (𝔟.jetProfile g q z a - 𝔟.jetProfile g q z' a) := by
  rw [jetPairing, jetPairing, sub_sub_sub_cancel_right, inner_comm, inner_comm (shiftedJetFiltration z' q),
      Filtration2.inner_indicator_eq_integral,
    Filtration2.inner_indicator_eq_integral, ← integral_sub (Filtration2.integrable_centered_val_inf_step _ _)
        (Filtration2.integrable_centered_val_inf_step _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem jetPairing_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.jetPairing g 0 q = 0 := sub_self _

theorem jetPairing_eq_integral (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.jetPairing g z q = ∫ a, (𝔟.jetProfile g q z a - 𝔟.jetProfile g q 0 a) := by
  rw [← jetPairing_sub_eq_integral, jetPairing_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem jetProfile_add_of_le {z : M.F} {R : ℝ} (hz : z.SupportedIn R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.jetProfile g (q + n) z a = 𝔟.jetProfile g q z a + n * 𝔟.growthRate :=
  𝔟.jet_intersection_dim_add_of_top_tail hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem jetProfile_succ_of_gt {z : M.F} {R : ℝ} (hz : z.SupportedIn R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.jetProfile g (q + 1) z a = 𝔟.jetProfile g q z (a - 1) := by
  rw [jetProfile, 𝔟.jet_intersection_dim_succ_of_bot hg (hz.high _ (by simpa using h)), jetProfile]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem jetProfile_zero_on_unit_interval {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.jetProfile g (2 * R) 0 a =
    R * 𝔟.growthRate := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact Filtration2.step_const_of_lt (by linarith [h.1])
  have top := 𝔟.jet_intersection_dim_add_of_top_tail hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => Filtration2.step_const_of_le (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [jet_intersection_dim_zero, zero_add, zero_add] at top
  rw [two_mul, jetProfile, 𝔟.jet_intersection_dim_add_of_bot_prefix hg R bot, top]

theorem jetPairing_succ_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.jetPairing g z (q + 1) =
    𝔟.jetPairing g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate) := by
  have h0 : (0 : M.F).SupportedIn R := Filtration2.zero_bounded.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [jetPairing_eq_integral, jetPairing_eq_integral, integral_shift_above_cutoff (𝔟.integrable_jetProfile_sub g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.jetProfile_add_of_le hg hz le, 𝔟.jetProfile_add_of_le hg h0 le, 𝔟.jetProfile_zero_on_unit_interval hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.jetProfile_add_of_le hg hz le, 𝔟.jetProfile_add_of_le hg h0 le]
    ring
  · intro a ha
    rw [𝔟.jetProfile_succ_of_gt hg hz _ ha, 𝔟.jetProfile_succ_of_gt hg h0 _ ha]

theorem normalized_jetPairing_sub_le (z z' : M.F) (q : ℕ) :
    |𝔟.jetPairing g z q / q - 𝔟.jetPairing g z' q / q| ≤ √𝔟.growthRate * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := abs_inner_sub_le_norm_mul_dist (Filtration2.indicator2 (𝔟.jets g q)) (shiftedJetFiltration z q) (shiftedJetFiltration z' q)
  rw [← Real.sqrt_sq (normOf_nonneg _), Filtration2.norm_indicator_sq, FiniteRankModel.val_eq_dim, 𝔟.val_jet hg,
      dist_shiftedJetFiltration,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', jetPairing, jetPairing, sub_sub_sub_cancel_right, inner_comm,
    inner_comm (shiftedJetFiltration z' q)]
  exact h

theorem tendsto_jetPairing_div_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) : Tendsto (fun q : ℕ => 𝔟.jetPairing g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate))) :=
  tendsto_div_of_eventual_increment fun _ hq => 𝔟.jetPairing_succ_of_bounded hg hz hq

theorem tendsto_jetPairing_div (z : M.F) : Tendsto (fun q : ℕ => 𝔟.jetPairing g z q / q) atTop (𝓝 (𝔟.localPairing g z)) := by
  refine tendsto_nhds_limUnder (exists_limit_of_uniform_approx fun ε hε => ?_)
  have lim := (Filtration2.tendsto_dist_truncate z).const_mul √𝔟.growthRate
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendsto_jetPairing_div_of_bounded hg (R := n) (Filtration2.truncate_supportedIn z n),
    fun q => (𝔟.normalized_jetPairing_sub_le hg _ _ q).trans hn.le⟩

theorem localPairing_eq_integral_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) :
    𝔟.localPairing g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate) :=
  tendsto_nhds_unique (𝔟.tendsto_jetPairing_div hg z) (𝔟.tendsto_jetPairing_div_of_bounded hg hz)

theorem localPairing_sub_le (z z' : M.F) : |𝔟.localPairing g z - 𝔟.localPairing g z'| ≤ √𝔟.growthRate * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_jetPairing_div hg z).sub (𝔟.tendsto_jetPairing_div hg z')).abs (𝔟.normalized_jetPairing_sub_le hg z z')

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
