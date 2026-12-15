/- Reading edition
Proves completeness estimates for uniformly approximable families, synchronizes
approximation levels, and extends cofinite bounds on intersections, relative values and
distances to every point.
-/

module

public import P.Auxiliary.U.UniformlyApproximableSupportFamilies
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace FamilyApproximation
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem pull_at_succ (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.generic_fiber_pull _ _ _ (pointToModel_ne_zero _),
      ← FrobeniusData.pointToModel_up_one, FrobeniusData.up_one_down_succ]

theorem controlledApprox_of_le_level {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedFamily M} {ε :
    ℝ} (h : ControlledApprox Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, ControlledApprox Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_growth_and_degree Λ).2.1.2 hc.1, fun s => (pull_at_succ 𝔠 _).symm ▸ hc.2 s⟩

theorem exists_common_controlledApprox (x y : ApproximableFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, ControlledApprox Λ x.1 f 𝔞 ε ∧ ControlledApprox Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨approxA, ha'⟩ := controlledApprox_of_le_level ha (le_max_left f g)
  obtain ⟨approxB, hb'⟩ := controlledApprox_of_le_level hb (le_max_right f g)
  exact ⟨_, approxA, approxB, ha', hb'⟩

theorem val_at_eq_growthRate (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.growthRate :=
    𝔟.dim_eval_eq_growthRate (pointToModel_ne_zero _)

theorem val_apply2 (x : ApproximableFamily Λ M) (s : OnePoint K) : val (x.1 s) = x.growthRate := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_val_sub_le_valDist _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_val_sub_le_valDist _ _).trans (hb.2 OnePoint.infty))
  rw [val_at_eq_growthRate] at h₁ h₂
  rw [ApproximableFamily.growthRate, ← FiniteRankModel.val_eq_dim, abs_le]
  constructor <;> linarith

theorem uniformlyApproximable_of_approx {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : ApproximableFamily Λ M,
    ∀ s, dist2 (g s) (c.1 s) ≤ ε) :
    UniformlyApproximable Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [valDist_triangle (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem exists_limit_of_uniform_dist_bound (c : ℕ → ApproximableFamily Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, dist2 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : ApproximableFamily Λ M, ∀ n s, dist2 (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => dist2 ((c n).1 s) b) atTop (𝓝 0) := fun s => exists_limit_of_cauchy _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have controlled_approx_of_same_point : ∀ n s, dist2 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [valDist_triangle (b s) ((c m).1 s) ((c n).1 s), valDist_comm (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, uniformlyApproximable_of_approx fun ε hε => ?_⟩, controlled_approx_of_same_point⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (controlled_approx_of_same_point n s).trans hn.le⟩

theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b a' b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  linarith [dist_sup_inf_le_add a b a' b', valDist_nonneg (a ⊔ a') (b ⊔ b')]

theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b a' b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  linarith [dist_sup_inf_le_add a b a' b', valDist_nonneg (a ⊓ a') (b ⊓ b')]

theorem tendsto_root_cofinite (f : ℕ) : Tendsto (Λ.exists_root_of_pow_eq f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.up_down2 f)).tendsto_cofinite

variable [Infinite K]

theorem tendsto_val_inf_at {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.inf2 𝔟).growthRate) :=
  (SaturatedFamily.tendsto_val_inf_apply ha hb).comp (tendsto_root_cofinite f)

theorem le_val_inf_of_eventually (x y : ApproximableFamily Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_controlledApprox x y (ε := ε / 4) (by positivity)
  have controlled_approx_of_same_point : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_val_sub_le_valDist (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      dist_inf_le_add (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.inf2 𝔟).growthRate :=
    ge_of_tendsto (tendsto_val_inf_at (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (controlled_approx_of_same_point t)).2])
  have h₂ : (𝔞.inf2 𝔟).growthRate ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedFamily.scaled_inter_rank_le_val_inf 𝔞 𝔟
      (pointToModel_ne_zero _)
  linarith [(abs_le.1 (controlled_approx_of_same_point s)).1]

theorem rel_le_of_eventually (x y : ApproximableFamily Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, val_apply2, sub_le_comm] at h ⊢
  exact le_val_inf_of_eventually x y h s

theorem dist_le_of_eventually (x y : ApproximableFamily Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, dist2 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : dist2 (x.1 s) (y.1 s) ≤ ε := by
  simp only [dist_eq_val_sub_two_inf, val_apply2] at h ⊢
  linarith [le_val_inf_of_eventually x y (c := (x.growthRate + y.growthRate - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem le_of_tendsto_rel_zero {x y : ApproximableFamily Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    rel_le_of_eventually x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem exists_limit_of_approx {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ApproximableFamily Λ M, ∀ᶠ s in cofinite, dist2 (c.1 s) (g s) ≤ ε) :
    ∃ c : ApproximableFamily Λ M, Tendsto (fun s => dist2 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := exists_limit_of_uniform_dist_bound c lim fun m n => dist_le_of_eventually _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [valDist_triangle ((c m).1 s) (g s) ((c n).1 s), valDist_comm (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (valDist_nonneg _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [valDist_triangle (b.1 s) ((c n).1 s) (g s), hb n s]

end FamilyApproximation
end LocalModels
end AuxiliaryTheory
