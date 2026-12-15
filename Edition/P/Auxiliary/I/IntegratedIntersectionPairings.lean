/- Reading edition
Defines a pairing by integrating intersection ranks twice, bounds it using monotone maps
that scale values, and identifies it with a cofinite limit of evaluation inner products.
-/

module

public import P.Auxiliary.S.SaturatedFiltrationsAndJetPairings
public import P.Auxiliary.F.FiltrationGramIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SaturatedFamily
theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_top_apply e).ge
theorem const_bot_le (𝔟 : SaturatedFamily M) : const ⊥ ≤ 𝔟 := fun e => (const_bot_apply e).le.trans bot_le
theorem inter_le_left (𝔟 otherFamily2 : SaturatedFamily M) : 𝔟.inf2 otherFamily2 ≤ 𝔟 := fun _ => inf_le_left
theorem inter_le_right (𝔟 otherFamily2 : SaturatedFamily M) : 𝔟.inf2 otherFamily2 ≤ otherFamily2 := fun _ => inf_le_right
theorem inter_eq_left2 {𝔟 otherFamily2 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily2) : 𝔟.inf2 otherFamily2 = 𝔟 :=
    SaturatedFamily.ext (funext fun e => inf_eq_left.2 (h e))
theorem inter_eq_right2 {𝔟 otherFamily2 : SaturatedFamily M} (h : otherFamily2 ≤ 𝔟) : 𝔟.inf2 otherFamily2 = otherFamily2 :=
  SaturatedFamily.ext (funext fun e => inf_eq_right.2 (h e))
theorem rank_const_bot : (const (⊥ : M.Sub Unit)).growthRate = 0 := by rw [growthRate_const, FiniteRankModel.dim_bot]
end SaturatedFamily

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)

def ratio_scalar_descends (χ : SaturatedFamily M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0)

theorem integrable_step_sub_baseline {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_comp_of_eventually_const c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SaturatedFamily.le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (SaturatedFamily.const_bot_le _)) χ h₀

theorem stepIntegral_congr {χ χ' : SaturatedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) :
    c.ratio_scalar_descends χ = c.ratio_scalar_descends χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [ratio_scalar_descends, ← hlo, h]

theorem stepIntegral_eq_zero {χ : SaturatedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.ratio_scalar_descends χ =
    0 := by simp [ratio_scalar_descends, h]

theorem stepIntegral_mono {χ χ' : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) (h₀' : χ' (SaturatedFamily.const ⊥) = 0)
    (top : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
        c.ratio_scalar_descends χ ≤ c.ratio_scalar_descends χ' :=
  integral_mono (c.integrable_step_sub_baseline h₀) (c.integrable_step_sub_baseline h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem mul_stepIntegral (r : ℝ) (χ : SaturatedFamily M → ℝ) : r * c.ratio_scalar_descends χ =
    c.ratio_scalar_descends fun 𝔟 => r * χ 𝔟 := by
  simp only [ratio_scalar_descends, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem stepIntegral_eq_sum_indicators {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    c.ratio_scalar_descends χ = ∑ S ∈ c.fin.toFinset, χ S * c.ratio_scalar_descends fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mul_stepIntegral]
  simp only [ratio_scalar_descends]
  rw [← integral_finsetSum _ fun S _ => c.integrable_step_sub_baseline (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_stepIntegral {ι : Type*} {l : Filter ι} {χ : ι → SaturatedFamily M → ℝ} {χ₀ : SaturatedFamily M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0) (h₀' : χ₀ (SaturatedFamily.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.ratio_scalar_descends (χ i)) l (𝓝 (c.ratio_scalar_descends χ₀)) := by
  simp only [fun i => c.stepIntegral_eq_sum_indicators (h₀ i), c.stepIntegral_eq_sum_indicators h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem pairing_eq_stepIntegral {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedFamily.const ⊤).localPairing g z = z.mean2) :
    c.localPairing g z = c.ratio_scalar_descends (·.localPairing g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def intersectionPairing : ℝ := c.ratio_scalar_descends fun 𝔟 => c'.ratio_scalar_descends fun otherFamily2 =>
    (𝔟.inf2 otherFamily2).growthRate
end SaturatedFiltration

structure RankScalingMap {L : Type*} [CompleteValuedLattice L] (f : SaturatedFamily M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedFamily.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.growthRate

theorem eval_rankScalingMap {p : K × K} (hp : p ≠ 0) : RankScalingMap (fun 𝔟 : SaturatedFamily M => 𝔟.eval2 p) 1 :=
  ⟨fun _ _ h => SaturatedFamily.eval_mono h p, SaturatedFamily.eval_const2 _ p, fun 𝔟 =>
      (𝔟.dim_eval_eq_growthRate hp).trans (one_mul _).symm⟩

theorem jet_rankScalingMap {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    RankScalingMap (fun 𝔟 : SaturatedFamily M => 𝔟.jets g q) q :=
  ⟨fun _ _ h => SaturatedFamily.jets_mono h g q, (SaturatedFamily.jet_const _ hg q).trans sigmaTensor_top, fun 𝔟 => 𝔟.val_jet hg q⟩

namespace RankScalingMap
variable {L : Type*} [CompleteValuedLattice L] {f : SaturatedFamily M → L} {q : ℝ} (h : RankScalingMap f q)
    {c c' : SaturatedFiltration M} {x y : Filtration2 L}
include h

theorem scaled_inter_rank_le_val_inf (𝔟 otherFamily2 : SaturatedFamily M) : q * (𝔟.inf2 otherFamily2).growthRate ≤
    val (f 𝔟 ⊓ f otherFamily2) :=
  h.val_eq _ ▸ Filtration2.val_mono (le_inf (h.mono (𝔟.inter_le_left otherFamily2)) (h.mono (𝔟.inter_le_right otherFamily2)))

theorem scaled_inter_rank_eq_of_le {𝔟 otherFamily2 : SaturatedFamily M} (le : 𝔟 ≤ otherFamily2) :
    q * (𝔟.inf2 otherFamily2).growthRate = val (f 𝔟 ⊓ f otherFamily2) := by
  rw [SaturatedFamily.inter_eq_left2 le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem scaled_inter_rank_eq_of_ge {𝔟 otherFamily2 : SaturatedFamily M} (le : otherFamily2 ≤ 𝔟) :
    q * (𝔟.inf2 otherFamily2).growthRate = val (f 𝔟 ⊓ f otherFamily2) := by
  rw [SaturatedFamily.inter_eq_right2 le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem map_const_bot : f (SaturatedFamily.const ⊥) = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos (by rw [h.val_eq,
    SaturatedFamily.rank_const_bot, mul_zero])

theorem val_inf_map_bot_left (S : L) : val (f (SaturatedFamily.const ⊥) ⊓ S) = 0 := by rw [h.map_const_bot,
    bot_inf_eq, CompleteValuedLattice.val_bot]
theorem val_inf_map_bot_right (S : L) : val (S ⊓ f (SaturatedFamily.const ⊥)) = 0 := by rw [inf_comm, h.val_inf_map_bot_left]

theorem inner_eq_stepIntegral (hx : ∀ a, x.step a = f (c.step a)) (y : Filtration2 L) :
    pairing2 x y = c.ratio_scalar_descends fun 𝔟 => pairing2 (Filtration2.indicator2 (f 𝔟)) y := by
  simp only [Filtration2.inner_eq_integral_centered_step x, SaturatedFiltration.ratio_scalar_descends, hx,
      h.top, Filtration2.inner_indicator_top]

theorem inner_eq_double_stepIntegral (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    pairing2 x y = c.ratio_scalar_descends fun 𝔟 => c'.ratio_scalar_descends fun otherFamily2 => val (f 𝔟 ⊓ f otherFamily2) := by
  rw [h.inner_eq_stepIntegral hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [inner_comm _ y, h.inner_eq_stepIntegral hy, Filtration2.inner_indicator_indicator, inf_comm (f 𝔟)]

theorem scaled_intersectionPairing_le_inner (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.intersectionPairing c' ≤ pairing2 x y := by
  have bot := fun 𝔟 => (h.scaled_inter_rank_eq_of_ge (SaturatedFamily.const_bot_le 𝔟)).trans (h.val_inf_map_bot_right _)
  have bot' := fun 𝔟 => (h.scaled_inter_rank_eq_of_le (SaturatedFamily.const_bot_le 𝔟)).trans (h.val_inf_map_bot_left _)
  simp only [h.inner_eq_double_stepIntegral hx hy, SaturatedFiltration.intersectionPairing, SaturatedFiltration.mul_stepIntegral]
  exact c.stepIntegral_mono (c'.stepIntegral_eq_zero bot') (c'.stepIntegral_eq_zero fun _ => h.val_inf_map_bot_left _)
    (c'.stepIntegral_congr fun _ => h.scaled_inter_rank_eq_of_ge (SaturatedFamily.le_const_top _)) fun a =>
      c'.stepIntegral_mono (bot _) (h.val_inf_map_bot_right _) (h.scaled_inter_rank_eq_of_le
          (SaturatedFamily.le_const_top _)) fun _ => h.scaled_inter_rank_le_val_inf _ _

theorem scaled_self_pairing_eq_norm_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.intersectionPairing c = norm2 x ^ 2 := by
  simp only [← inner_self, h.inner_eq_double_stepIntegral hx hx, SaturatedFiltration.intersectionPairing,
      SaturatedFiltration.mul_stepIntegral]
  refine c.stepIntegral_congr fun a => c.stepIntegral_congr fun b => ?_
  rcases le_total a b with le | le
  exacts [h.scaled_inter_rank_eq_of_ge (c.anti le), h.scaled_inter_rank_eq_of_le (c.anti le)]
end RankScalingMap

theorem SaturatedFiltration.tendsto_inner_eval_cofinite [Infinite K] (c c' : SaturatedFiltration M) :
    Tendsto (fun s : OnePoint K => pairing2 (c.eval2 (point2 s)) (c'.eval2 (point2 s))) cofinite (𝓝 (c.intersectionPairing c')) := by
  have read := fun s => eval_rankScalingMap (M := M) (pointToModel_ne_zero s)
  simp only [fun s => (read s).inner_eq_double_stepIntegral (c := c) (c' := c') (x := c.eval2 (point2 s)) (y := c'.eval2 (point2 s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_stepIntegral (fun s => c'.stepIntegral_eq_zero fun _ => (read s).val_inf_map_bot_left _)
      (c'.stepIntegral_eq_zero fun 𝔟 => ?_) fun a =>
    c'.tendsto_stepIntegral (fun s => (read s).val_inf_map_bot_right _) ?_ fun b =>
        SaturatedFamily.tendsto_val_inf_apply (c.deg a) (c'.deg b)
  · rw [SaturatedFamily.inter_eq_left2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot]
  · rw [SaturatedFamily.inter_eq_right2 (SaturatedFamily.const_bot_le _), SaturatedFamily.rank_const_bot]

theorem tendsto_affine_of_onePoint {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (point2 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem SaturatedFiltration.genericInner_eq_intersectionPairing [Infinite K] (c c' : SaturatedFiltration M) :
    c.genericInner c' = c.intersectionPairing c' :=
  (tendsto_affine_of_onePoint (F := fun p => pairing2 (c.eval2 p) (c'.eval2 p)) (c.tendsto_inner_eval_cofinite c')).limUnder_eq

end LocalModels
end AuxiliaryTheory
