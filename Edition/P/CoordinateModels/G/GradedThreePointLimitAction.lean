/- Reading edition
Combines convergence of truncated fibers with projection estimates and binomial shift
bounds to identify the three-point limit away from zero and one with a diagonal unit
action.
-/

module

public import P.CoordinateModels.G.GradedPolynomialWindowSections
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.PrimeCoordinates.S.ScaledProjectiveFiberAtOne
import P.PrimeCoordinates.C.ChartInterpolationOfTruncatedVectors
import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.GradedThreePointLimits
open LocalModels FiniteRankModel MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds

section Limits
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem le_step_of_tendsto_rel_le {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, ValuedLattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ValuedLattice.le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (ValuedLattice.rel_triangle _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (Filtration2.sq_mul_rel_le_dist_sq (x n) x₀ a hr)

theorem tendsto_rescaled_normalize_trunc {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (normalizeTrunc R z) z) atTop (𝓝 0) := by
  refine (Filtration2.tendsto_dist_truncate z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine Filtration2.ext (funext fun a => ?_)
  rw [(boundedBy_rounded_truncation R z).1 a, normalize_trunc_step, Filtration2.step_truncate, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_window_complement_growth_zero (G : IntegerGrading M) :
    Tendsto (fun R : ℕ => FiniteRankModel.growthRate (1 - G.prob (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.rank_one_sub_sum_proj_tendsto_zero.comp lim).congr fun R => ?_
  refine congrArg (fun e => FiniteRankModel.growthRate (1 - e)) (G.ext_mul_proj fun i => ?_)
  rw [sum_projection_mul_projection, G.setProj_mul_proj]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem rel_map_le_growth_of_fixed {u e : M.toSubmoduleModel.endomorphismAlgebra} {P B : M.Sub Unit} (h :
    ∀ v ∈ toSubmodule2 P, e.1 v = v → u.1 v ∈ toSubmodule2 B) :
    ValuedLattice.rel (P.mapEnd u : M.Sub Unit) B ≤ FiniteRankModel.growthRate (1 - e) := by
  have le : (P ⊓ SubmoduleModel.Sub.comapEnd (1 - e) ⊥).mapEnd u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (SubmoduleModel.Sub.mem_bot2.1 hx.2) ()
    exact toSubmodule_mono le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := rel_map_le_dim_sub_add u inf_le_left le
  rw [dim_bot, dim_eq_endo_add_ker (1 - e) P] at this
  linarith [dim_mono (endoMap_le_endoRange (1 - e) P), dim_endoRange (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

@[simp] theorem projectiveTriple_zero (a b c : M.F) : threePointFun a b c ((0 : PrimeFieldClosure p) :
    OnePoint (PrimeFieldClosure p)) = a := by simp [threePointFun]
@[simp] theorem projectiveTriple_one (a b c : M.F) : threePointFun a b c ((1 : PrimeFieldClosure p) :
    OnePoint (PrimeFieldClosure p)) = b := by simp [threePointFun]
@[simp] theorem projectiveTriple_infty (a b c : M.F) : threePointFun a b c OnePoint.infty = c := by simp [threePointFun]

theorem mem_threePoints_iff {v : OnePoint (PrimeFieldClosure p)} :
    v ∈ threePoints p ↔ v = (0 : PrimeFieldClosure p) ∨ v = (1 : PrimeFieldClosure p) ∨ v = OnePoint.infty := by simp [threePoints]

theorem sum_threePoints (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ threePoints p, f v = f (0 : PrimeFieldClosure p) + f (1 : PrimeFieldClosure p) + f OnePoint.infty := by
  classical
  rw [threePoints, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem threePointLimit_eq_genericFiber (T : FiltrationConfiguration M) (t : PrimeFieldClosure p) :
    supportFiberLimit p (threePoints p) (threePointFun T.x₀ T.x₁ T.x') t =
        T.exists_geometric_base_change.supportFiltration.eval2 (t, 1) := by
  refine supportFiberLimit_eq_filtration p _ _ _ T.exists_geometric_base_change ![(0 : PrimeFieldClosure p),
      OnePoint.infty, (1 : PrimeFieldClosure p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [mem_threePoints_iff]
    tauto
  · fin_cases v <;> simp [Data2.ratio_scalar_descends, FiltrationConfiguration.exists_geometric_base_change,
      FiltrationConfiguration.threeBranchMatrices, point2]
  · fin_cases v <;> simp [FiltrationConfiguration.exists_geometric_base_change]

theorem dist_threePointLimit_le (a b c a' b' c' : M.F) (s : OnePoint (PrimeFieldClosure p)) :
    dist (supportFiberLimit p (threePoints p) (threePointFun a b c) s) (supportFiberLimit p (threePoints p) (threePointFun a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sum_threePoints] using dist_supportFiberLimit_le p (threePoints p) (threePointFun a b c) (threePointFun a' b' c') s

theorem threePointLimit_step_le_shift {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (supportFiberLimit p (threePoints p) (threePointFun a b c) s).step r ≤ (supportFiberLimit p (threePoints p)
        (threePointFun a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (PrimeFieldClosure p) → ℝ := fun v => if v = (0 : PrimeFieldClosure p) then α else if v =
      (1 : PrimeFieldClosure p) then β else γ
  have sum : ∑ v ∈ threePoints p, k v = α + β + γ := by simp [sum_threePoints, k]
  rw [← Filtration2.step_translate, ← sum, ← supportFiberLimit_translate]
  refine supportFiberLimit_step_mono p _ _ _ s (fun v hWitness => ?_) r
  rcases mem_threePoints_iff.1 hWitness with rfl | rfl | rfl <;> simpa [k]

theorem threePointLimit_prime_pow_smul (a b c : M.F) (e : ℕ) (t : PrimeFieldClosure p) :
    supportFiberLimit p (threePoints p) (threePointFun ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • supportFiberLimit p (threePoints p) (threePointFun a b c) (t ^ p ^ e : PrimeFieldClosure p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (embed2 p) = threePoints p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, projective_embedding_zero,
        primeFieldProjectiveEmbedding_one, projective_embedding_infty, threePoints]
  have h := supportFiberLimit_prime_smul p (threePointFun a b c) ((FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [exists_root_of_pow_eq, FrobeniusData.down_up2, nodes, FibreLimits.up_frobenius_coe] at h
  rw [← h]
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  rcases mem_threePoints_iff.1 hWitness with rfl | rfl | rfl <;> simp

variable (G : IntegerGrading M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_shiftedStep_genericFiber (t : PrimeFieldClosure p) :
    Tendsto (fun R => (component2 G b R).exists_geometric_base_change.supportFiltration.eval2 (t,
        1)) atTop (𝓝 (supportFiberLimit p (threePoints p) (threePointFun (affineLineGrading G) b
        (oppositeAffineGrading G)) t)) := by
  have lim := ((tendsto_rescaled_normalize_trunc (z := affineLineGrading G) fun a => by rw [affineLineGrading_step,
      affineLineGrading_step, Int.ceil_intCast]).add
    (tendsto_rescaled_normalize_trunc int)).add (tendsto_rescaled_normalize_trunc (z :=
        oppositeAffineGrading G) fun a => by rw [oppositeAffineGrading_step, oppositeAffineGrading_step,
        Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← threePointLimit_eq_genericFiber]
  exact dist_threePointLimit_le ..

theorem threePointLimit_eq_unitAction (low : ∀ n, HasShiftBound (fun l : ℤ =>
    b.step l) n (G.subst_computed_inputs (binomialSequence (PrimeFieldClosure p) (-1) (-1) n))) {t : PrimeFieldClosure p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (hu : u.1 = G.subst_computed_inputs fun H => t⁻¹ ^ H) :
    supportFiberLimit p (threePoints p) (threePointFun (affineLineGrading G) b (oppositeAffineGrading G)) t = unitAction u b := by
  have hStepLe3 : ∀ l : ℤ, (b.step l).mapEnd u.1 ≤ (supportFiberLimit p (threePoints p) (threePointFun
      (affineLineGrading G) b (oppositeAffineGrading G)) t).step l := fun l => by
    refine le_step_of_tendsto_rel_le (tendsto_shiftedStep_genericFiber G int t) (tendsto_window_complement_growth_zero G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact rel_map_le_growth_of_fixed fun v hb hWitness => hu ▸ diagonal_mem_genericFiber_step G low hWitness hR hb h₀ h₁
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) (le_of_eq ?_)).symm
  · rw [unitAction_step, int]
    exact (hStepLe3 _).trans (Filtration2.anti _ (Int.le_ceil a))
  · rw [firstMoment_supportFiberLimit, sum_threePoints, projectiveTriple_zero, projectiveTriple_one,
      projectiveTriple_infty, add_right_comm, affine_firstMoments_add_eq_zero, zero_add]
    rw [unitAction, FiniteRankModel.mapFiltration, Filtration2.degree_map2]

end AuxiliaryTheory.CoordinateModels.GradedThreePointLimits
