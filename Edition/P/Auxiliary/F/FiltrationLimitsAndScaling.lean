/- Reading edition
Bounds filtration step valuations by shifted steps plus a distance term. Inequalities and
equalities of step valuations pass to limits, and scaling, truncation and translation are
monotone or continuous.
-/

module

public import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
public import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem val_step_le_shift_add_dist (x y : Filtration2 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (sq_mul_rel_le_dist_sq x y a hr)
  have := val_mono (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem val_step_le_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → Filtration2 L}
    {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_val_step_left y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := val_step_le_shift_add_dist x₀ (x n) a hr
  have h₂ := val_step_le_shift_add_dist (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem extendedGroupLaw_eq_of_tendsto {L' : Type*} [CompleteValuedLattice L'] {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → Filtration2 L}
    {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.extendedGroupLaw = y₀.extendedGroupLaw :=
  extendedGroupLaw_eq_of_tail _ fun a => by
    rw [distribution_Ici]
    exact le_antisymm (val_step_le_of_tendsto hy hx (fun n b => (h n b).ge) a)
      (val_step_le_of_tendsto hx hy (fun n b => (h n b).le) a)

theorem smul_mono2 (t : ℝ≥0) {x y : Filtration2 L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [smul_eq_actOn, smul_eq_actOn, step_scale, step_scale]
  split_ifs
  exacts [le_rfl, h _]

theorem truncate_mono (A : ℝ≥0) {x y : Filtration2 L} (h : x ≤ y) : x.truncate2 A ≤ y.truncate2 A := fun a => by
  rw [step_truncate, step_truncate]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem smul_translate {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (c : ℝ) :
    t • x.translate2 c = (t • x).translate2 (t * c) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [smul_step_of_ne_zero ht, step_translate, step_translate, smul_step_of_ne_zero ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_translate {α : Type*} {l : Filter α} {x : α → Filtration2 L} {c : α → ℝ} {x₀ : Filtration2 L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).translate2 (c n)) l (𝓝 (x₀.translate2 c₀)) := by
  have bound : ∀ n, dist ((x n).translate2 (c n)) (x₀.translate2 c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(mass2 L) :=
    fun n => (dist_triangle _ (x₀.translate2 (c n)) _).trans (add_le_add (dist_translate_translate _ _ _).le
      (dist_le_of_le_translate (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(mass2 L))

end Filtration2
end AuxiliaryTheory
