/- Reading edition
Combines finite and infinite evaluation inequalities with normalized limits to bound a
height and norm expression by a depth-weighted Busemann slope.
-/

module

public import P.Auxiliary.S.ShearSupportWitnessAndLimits
public import P.Auxiliary.U.UniformShearSupportEvaluation
import P.Auxiliary.N.NegligibleNormalizedEvaluationErrors

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
variable {R : GrowthScale} {S : FinitePlace2 R}

def threeBranchMatrices (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem eventually_injective_int_cast (k : ℕ) : Function.Injective (threeBranchMatrices k) := fun v w h => by
  simp only [threeBranchMatrices] at h
  exact Fin.ext (by omega)

def den : Place2 → IntegerSequence
  | .fin _ => 1
  | .inf u => constantLift u
theorem sum_term_eq_triple_form (𝔭 : Place2) (X Y : IntegerProcess) : 𝔭.tripleForm X Y = den 𝔭 • X + 𝔭.convolveMatrix • Y := by
  cases 𝔭 <;> simp [Place2.tripleForm, den, Place2.convolveMatrix]
theorem numerator_denominator_bounds {𝔭 : Place2} (h : 𝔭.withinBounds R) : R.ExpBounded 𝔭.convolveMatrix ∧ R.ExpBounded (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, GrowthScale.exponential_bound_const 1⟩, ⟨GrowthScale.exponential_bound_const 1, h.2.1⟩]
theorem eventually_coprime_avoid_nodes {𝔭 : Place2} (h : 𝔭.withinBounds R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.convolveMatrix i) (den 𝔭 i) ∧ ∀ v, 𝔭.convolveMatrix i ≠ threeBranchMatrices k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendsto_log_div_J {𝔭 : Place2} (h : 𝔭.withinBounds R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log_div

theorem height_inequality_of_normalized_limits {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.DegreeCompatible y x.1) (hz : S.DegreeCompatible z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * MetricCone.norm2 (y i).center2 ^ 2 -
      k * (L i * MetricCone.norm2 (z i).center2 * MetricCone.norm2 (y i).center2) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * norm2 x ^ 2 - k * (l * norm2 c * norm2 x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (FinitePlace2.DegreeCompatible.tendsto_scaled_norm hy).2.1
  have nz := (FinitePlace2.DegreeCompatible.tendsto_scaled_norm hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1).sub ((FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ShearSupportWitness Z α γ w (k + 1) (threeBranchMatrices k) a)

abbrev pieceRange (S : FinitePlace2 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem uniform_support_data (i : ℕ) : UniformShearSupport S.d (F.E i) (pieceRange S a i) (S.d.D (F.seq2 i)) (MetricCone.norm2 (F.seq2 i).center2) where
  mappedLift v := by rw [F.mappedLift, threeBranchMatrices, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.D_modularAction _ (F.rep.1.fin i)
  norm v := by
    have center2 : (F.g v i • F.seq2 i).center2 = F.g v i • (F.seq2 i).center2 := by
      rw [EquivariantModel.smul_eq_actOn, Filtration2.center2, EquivariantModel.degree_actOn]; rfl
    rw [F.z, center2, MetricCone.norm2, MetricCone.norm2, ← dist_smul (F.g v i) (F.seq2 i).center2 0, EquivariantModel.smul_eq_actOn _ _ 0,
      EquivariantModel.actOn_zero]

theorem support_zero_eq_base (i : ℕ) : (F.E i).z 0 = F.seq2 i := by
  rw [F.z, F.hOne4 0 rfl, Pi.one_apply, one_smul]

theorem tendsto_normalized_error_zero : Tendsto (fun i => evaluationError S.c₀ (k + 1) (pieceRange S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.H_eq_map_weight]
  exact tendsto_evaluationError_div_lam_sq_J _ _ _ (eventually_ceil_mul_lambda_le S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem finite_evaluation_height_le_slope {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (u i, 1))) :
    (Place2.fin u).depth R * norm2 x ^ 2 - k * ((Place2.fin u).depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ (Place2.fin u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.fin u)).ν (S.truncate2 a (S.K Z w))) := by
  have zero : (Place2.fin 1).depth R = 0 := by
    simpa [Place2.depth, Place2.u, GrowthScale.budget] using GrowthScale.ultralimit_eq_of_tendsto (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have hApply := S.finitePair_mul_pow_eq u 1 u 1 x (S.truncate2 a (S.K Z w)) (by simp) hu zero (GrowthScale.exponential_bound_const 1) (by simp)
  rw [Nat.cast_one, one_smul] at hApply
  rw [← hApply]
  refine height_inequality_of_normalized_limits hy F.rep (tendsto_log_div_J hu).1 (S.tendsto_finitePair_limit hu.2.1 hy F.rep) (tendsto_normalized_error_zero F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [support_zero_eq_base, Place2.u] using (uniform_support_data F i).fin S.hA.localEvaluation hi

theorem infinite_evaluation_height_le_slope {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (1, u i)) ∧ LocalModels.IsIntegerStep (y i) (F.E i).degree2) :
    (Place2.inf u).depth R * norm2 x ^ 2 - k * ((Place2.inf u).depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ (Place2.inf u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.inf u)).ν (S.truncate2 a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) ((k + 1) * pieceRange S a i) ∧ LocalModels.IsIntegerStep (F.seq2 i) (pieceRange S a i) ∧
      (((k + 1) * pieceRange S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (pieceRange S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, eventually_ceil_mul_lambda_le S (2 * a)] with i e hi hr
    have hCastLe : (((k + 1) * pieceRange S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, hCastLe, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) hCastLe, ?_⟩
    · simpa [LocalModels.Data2.degree2, F.range, pieceRange] using e.2
    · simpa only [support_zero_eq_base, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendsto_log_div_J hu).1.mul
    ((S.infinite_stage_factor_spec hu).laurentVolumeCorrection x (S.truncate2 a (S.K Z w)) y F.seq2 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine height_inequality_of_normalized_limits hy F.rep (tendsto_log_div_J hu).1
    (G := fun i => S.d.laurentVolumeCorrection (y i) (F.seq2 i) ((k + 1) * pieceRange S a i) (pieceRange S a i) (u i)) (lim.congr' ?_)
    (tendsto_normalized_error_zero F) k ?_
  · filter_upwards [log] with i hi
    simp only [Place2.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [support_zero_eq_base, Place2.u] using (uniform_support_data F i).inf2 S.hA.localEvaluation hi

theorem evaluation_height_le_slope {𝔭 : Place2} (h : 𝔭.withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (𝔭.convolveMatrix i, den 𝔭 i)) ∧ LocalModels.IsIntegerStep (y i) (F.E i).degree2) :
    𝔭.depth R * norm2 x ^ 2 - k * (𝔭.depth R * norm2 (S.K Z w) * norm2 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.truncate2 a (S.K Z w))) := by
  have main : 𝔭.depth R * norm2 x ^ 2 - k * (𝔭.depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ 𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.truncate2 a (S.K Z w))) := by
    cases 𝔭
    exacts [finite_evaluation_height_le_slope F h hy (e.mono fun _ => And.left), infinite_evaluation_height_le_slope F h hy e]
  have depth := (tendsto_log_div_J h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.norm_truncate_le a _, S.D_le_ht hy, F.ht]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
