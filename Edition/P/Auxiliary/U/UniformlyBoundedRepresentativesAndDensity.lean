/- Reading edition
Establishes monotonicity and action invariance of integer-step and uniformly bounded
filtrations, constructs minimal-height uniformly bounded representatives, and deduces
continuous extension principles, isometric group actions, and map continuity.
-/

module

public import P.Auxiliary.H.HeightFunctionalAndTruncationProperties
public import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

namespace UniformStepBounds
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem isIntegerStep_mono (h : LocalModels.IsIntegerStep y ρ) (hρ : ρ ≤ ρ') : LocalModels.IsIntegerStep y ρ' := by
  have hRhoCastLe : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hRhoCastLe)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem isIntegerStep_modularAction {A : EquivariantModel K} {y : A.M.F} (h : LocalModels.IsIntegerStep y ρ)
    (g : finiteRenamingGroup) : LocalModels.IsIntegerStep (A.modularAction g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.actOn_step, A.actOn_step, ← h.1 a]
  · rw [A.actOn_step, h.2.1]; exact map_top _
  · rw [A.actOn_step, h.2.2]; exact map_bot _

theorem uniformlyBounded_mono {A : ArithmeticModel} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ →
    A.M.F} (h : A.UniformlyBounded lam c y) (hc : c ≤ c') :
    A.UniformlyBounded lam c' y := fun i => ⟨(h i).1, isIntegerStep_mono (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem uniformlyBounded_modularAction {A : ArithmeticModel} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ →
    A.M.F} (h : A.UniformlyBounded lam c y) (g : ProjectiveVarieties2) :
    A.UniformlyBounded lam c fun i => A.toEquivariantModel.modularAction (g i) (y i) := fun i =>
        ⟨(h i).1.modularAction _, isIntegerStep_modularAction (h i).2 _⟩
end UniformStepBounds

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem tendsto_lam_atTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_atTop.mono_left R.hU)

theorem eventually_one_le_lam : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_lam_atTop.eventually_ge_atTop 1

theorem eventually_lam_sq_le_J_rpow : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.eventualGrowthBound, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hIndexJ (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem DegreeCompatible.refine_uniformlyBounded {x : S.ambientCone} {y : ℕ → S.A.M.F} (h : S.DegreeCompatible y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.DegreeCompatible y' x ∧ (∀ i, LocalModels.IsIntegerStep (y' i) (ρ i)) ∧ S.A.UniformlyBounded S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have hRhoIsBigO : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.eventually_lam_sq_le_J_rpow, S.eventually_one_le_lam] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, component2, e⟩ := exists_admissible_eventually_eq y ρ (hy.mono fun i hi => ⟨h.1.fin i,
      hi⟩) hRhoIsBigO h.1.mean h.1.height
  refine ⟨y', h.of_uniform_approx adm (tendsto_const_nhds.congr' ?_), component2,
    fun i => ⟨adm.fin i, UniformStepBounds.isIntegerStep_mono (component2 i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem exists_uniformlyBounded_rep_ht_eq_D {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ S.A.UniformlyBounded S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, component2⟩ := S.exists_integerStep_rep_ht_eq_D hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, UniformStepBounds.isIntegerStep_mono (component2 i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem exists_common_bounded_reps {x z : S.X} (hx : x ∈ ⋃ a, S.boundedStepPoints a) (hz : z ∈ ⋃ a, S.boundedStepPoints a) :
    ∃ c y y', 1 ≤ c ∧ S.DegreeCompatible y x.1 ∧ S.DegreeCompatible y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.UniformlyBounded S.lam c y ∧ S.A.UniformlyBounded S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := exists_uniformlyBounded_rep_ht_eq_D hx
  obtain ⟨y', h', hD', sl'⟩ := exists_uniformlyBounded_rep_ht_eq_D hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', UniformStepBounds.uniformlyBounded_mono sl (by omega),
    UniformStepBounds.uniformlyBounded_mono sl' (by omega)⟩

theorem mem_iUnion_bounded_of_rep {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.DegreeCompatible y x.1) (sl :
    S.A.UniformlyBounded S.lam c y) :
    x ∈ ⋃ a, S.boundedStepPoints a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem eq_of_eq_on_bounded_reps {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.DegreeCompatible y x.1 → S.A.UniformlyBounded S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.dense_iUnion_bounded hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_common_bounded_reps hx hx
  exact h x c y hy sl

theorem eq_of_eq_on_bounded_reps_prod {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.DegreeCompatible y x.1 → S.DegreeCompatible y' z.1 → S.A.UniformlyBounded S.lam c y →
      S.A.UniformlyBounded S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.dense_iUnion_bounded.prod S.dense_iUnion_bounded) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := exists_common_bounded_reps hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem isometry_smul2 (g : ProjectiveVarieties2) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, GramCone.pairing2 (g • x) (g • z) = GramCone.pairing2 x z := fun x z => S.gram_renameCone g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.dist_sq_eq_integral_shiftOverlap, GramCone.dist_sq_eq_integral_shiftOverlap, e, e, e]

theorem CATZeroModel.BoxEstimates.continuous_map3 {v : S.CATZeroModel} (h : v.BoxEstimates) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.dist_le3 x y).continuous
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
