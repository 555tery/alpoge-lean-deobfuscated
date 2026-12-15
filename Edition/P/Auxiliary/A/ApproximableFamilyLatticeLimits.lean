/- Reading edition
Characterizes meets and joins of approximable families through cofinite convergence to
pointwise lattice operations and establishes the valuation identity for growth rates.
-/

module

public import P.Auxiliary.U.UniformApproximationOfGradedFamilies

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace FamilyApproximation
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem isCompatible_const (S : M.Sub Unit) : UniformlyApproximable Λ fun _ => S := by
  have e : (SaturatedFamily.const S).at Λ 0 = fun _ => S := funext fun s => SaturatedFamily.eval_const2 S _
  exact e ▸ ApproximableFamily.uniformlyApproximable_at (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 0

theorem val_strictMono2 : StrictMono (ApproximableFamily.growthRate : ApproximableFamily Λ M → ℝ) := fun x y h => by
  have hle : x.growthRate ≤ y.growthRate := val_mono (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (ApproximableFamily.ext fun s => eq_of_le_of_val_le (h.le s) ?_)
  rw [val_apply2, val_apply2, e]

theorem uniformlyApproximable_of_dist_eq {g : OnePoint K → M.Sub Unit} {a : ℕ → ApproximableFamily Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (g s))))
    (h : ∀ n s, dist2 (g s) ((a n).1 s) = |val (g s) - (a n).growthRate|) : UniformlyApproximable Λ g :=
        uniformlyApproximable_of_approx fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).growthRate|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem exists_ub_tendsto_val_of_monotone (a : ℕ → ApproximableFamily Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).growthRate) atTop (𝓝 b.growthRate) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [val_apply2] using CompleteValuedLattice.tendsto_val_iSup (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, uniformlyApproximable_of_dist_eq lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [valDist_comm, valDist_of_le (le n s), ← val_apply2 (a n) s, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem exists_lb_tendsto_val_of_antitone (a : ℕ → ApproximableFamily Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).growthRate) atTop (𝓝 b.growthRate) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).growthRate) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [val_apply2] using CompleteValuedLattice.tendsto_val_iInf (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, uniformlyApproximable_of_dist_eq lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [valDist_of_le (le n s), ← val_apply2 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (val_mono (le n s)))]

theorem tendsto_val_of_dist_tendsto_zero2 {c : ApproximableFamily Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => dist2 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.growthRate) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← val_apply2 c s]
    exact abs_val_sub_le_valDist _ _) h)

private theorem rel_le_dist3 {L : Type*} [Lattice L] [ValuedLattice L] (a b : L) : rel a b ≤ dist2 a b := by
  linarith [valDist_eq_rel_add_rel a b, rel_nonneg b a]

variable [Infinite K]

section FiniteDegree
variable {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ)
include ha hb

theorem tendsto_dist_inf_at :
    Tendsto (fun s => dist2 ((𝔞.inf2 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.inf2 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun _ =>
        inf_le_left) _) (SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right) _)
  simpa only [valDist_of_le (le _), val_at_eq_growthRate, sub_self] using
    (tendsto_val_inf_at (Λ := Λ) ha hb f).sub_const (𝔞.inf2 𝔟).growthRate

theorem tendsto_dist_join_at :
    Tendsto (fun s => dist2 ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.join2 𝔟).at Λ f s := fun s =>
    sup_le (SaturatedFamily.eval_mono SaturatedFamily.le_join_left2 _) (SaturatedFamily.eval_mono SaturatedFamily.le_join_right _)
  have e : ∀ s, dist2 ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.inf2 𝔟).growthRate := fun s => by
    have := val_sup_add_val_inf2 (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [val_at_eq_growthRate, val_at_eq_growthRate] at this
    rw [valDist_comm, valDist_of_le (le s), val_at_eq_growthRate]
    linarith [SaturatedFamily.growthRate_join_add_inf ha hb]
  simpa only [e, sub_self] using (tendsto_val_inf_at (Λ := Λ) ha hb f).sub_const (𝔞.inf2 𝔟).growthRate
end FiniteDegree

theorem exists_approx_pointwise_inf (x y : ApproximableFamily Λ M) : ∃ m : ApproximableFamily Λ M, Tendsto (fun s =>
    dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  exists_limit_of_approx fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_controlledApprox x y (ε := ε / 3) (by positivity)
    refine ⟨ApproximableFamily.gen Λ f _ (ha.1.inf2 hb.1), ?_⟩
    filter_upwards [(tendsto_dist_inf_at (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := valDist_triangle ((𝔞.inf2 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := dist_inf_le_add (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [valDist_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem exists_join (x y : ApproximableFamily Λ M) : ∃ j : ApproximableFamily Λ M, Tendsto (fun s =>
    dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  exists_limit_of_approx fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_controlledApprox x y (ε := ε / 3) (by positivity)
    refine ⟨ApproximableFamily.gen Λ f _ (ha.1.join2 hb.1), ?_⟩
    filter_upwards [(tendsto_dist_join_at (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := valDist_triangle ((𝔞.join2 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := dist_sup_le_add (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [valDist_comm] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem isGLB_of_tendsto_dist_inf {x y m : ApproximableFamily Λ M} (h : Tendsto (fun s => dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => le_of_tendsto_rel_zero h fun s => (rel_anti_right _ ?_).trans (rel_le_dist3 _ _),
    fun w hw => le_of_tendsto_rel_zero h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [valDist_comm]
    exact (rel_mono_left (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (rel_le_dist3 _ _)

theorem isLUB_of_tendsto_dist_sup {x y j : ApproximableFamily Λ M} (h : Tendsto (fun s => dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => le_of_tendsto_rel_zero h fun s => ?_,
    fun w hw => le_of_tendsto_rel_zero h fun s => (rel_anti_right _ ?_).trans (rel_le_dist3 _ _)⟩
  · rw [valDist_comm]
    refine (rel_mono_left ?_ _).trans (rel_le_dist3 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_dist_inf_of_isGLB {x y m : ApproximableFamily Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => dist2 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := exists_approx_pointwise_inf x y
  rwa [h.unique (isGLB_of_tendsto_dist_inf hm)]

theorem tendsto_dist_sup_of_isLUB {x y j : ApproximableFamily Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => dist2 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := exists_join x y
  rwa [h.unique (isLUB_of_tendsto_dist_sup hj)]

theorem val_sup_add_val_inf {x y j m : ApproximableFamily Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.growthRate + m.growthRate = x.growthRate + y.growthRate := by
  have h := (tendsto_val_of_dist_tendsto_zero2 (tendsto_dist_sup_of_isLUB hj)).add (tendsto_val_of_dist_tendsto_zero2
      (tendsto_dist_inf_of_isGLB hm))
  simp only [val_sup_add_val_inf2, val_apply2] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem exists_lub_directed (S : Set (ApproximableFamily Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : ApproximableFamily Λ M => (exists_join x y).imp fun _ => isLUB_of_tendsto_dist_sup
  choose m hm using fun x y : ApproximableFamily Λ M => (exists_approx_pointwise_inf x y).imp fun _ => isGLB_of_tendsto_dist_inf
  let : Lattice (ApproximableFamily Λ M) :=
    { (inferInstance : PartialOrder (ApproximableFamily Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (ApproximableFamily Λ M) :=
    { top := ⟨_, isCompatible_const ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, isCompatible_const ⊥⟩, bot_le := fun _ _ => bot_le }
  let : ValuedLattice (ApproximableFamily Λ M) :=
    ⟨ApproximableFamily.growthRate, fun x y => val_sup_add_val_inf (hj x y) (hm x y), val_strictMono2, fun a h _ =>
        exists_ub_tendsto_val_of_monotone a h, fun a h _ => exists_lb_tendsto_val_of_antitone a h⟩
  exact exists_isLUB2 S

end FamilyApproximation
end LocalModels
end AuxiliaryTheory
