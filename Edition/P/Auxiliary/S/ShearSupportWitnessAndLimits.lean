/- Reading edition
Defines a shear support witness packaging elementary orbit updates and integral support
data, constructs it under scale separation, derives prime-reduction distance and norm
limits, and applies it to coprime linear combinations.
-/

module

public import P.Auxiliary.L.LevelWitnessModelInstance
import P.Auxiliary.H.HeightModelWeightAndGramEstimates
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ClassWordShearEvaluationBounds
import P.Auxiliary.L.LimitTransferOfGramAndDistanceBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone ClassWordReduction
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
structure ShearSupportWitness {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarieties2
  hOne4 : ∀ v, N v = 0 → g v = 1
  hApprox24 : ∀ v δ, R.ApproxEqualProcesses (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : IntegerSequence) • Z γ) δ)
  seq2 : ℕ → S.A.M.F
  rep : S.DegreeCompatible seq2 (S.truncate2 a (S.K Z w)).1
  ht : S.ht seq2 ≤ S.D (S.K Z w)
  E : ℕ → ArithmeticModel.IntegralSupportData S.A k
  mappedLift : ∀ i v, (E i).mappedLift v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • seq2 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_eq_map_weight : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_elementary_shear (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjectiveVarieties2, (u = 0 → g = 1) ∧
      ∀ δ, R.ApproxEqualProcesses (g • Z δ) (Function.update Z α (Z α + (fun _ => u : IntegerSequence) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have hAddSmulEq : Z α + (fun _ => u : IntegerSequence) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [hAddSmulEq, Function.update_eq_self, one_smul]
    exact .refl2 _
  · have small : R.ImportedBelow (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hDataZ.coordinate2 γ).le_ack_five_factorial_add.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hIndexJ, ← Real.exp_log hIndexJ, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨scale, law⟩ := GrowthScale.box_update_add_small_shift hDataZ α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNonzero.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws hDataZ.1 scale.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem exists_shearSupportWitness (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ShearSupportWitness Z α γ w k N a) := by
  choose g hOne4 hApprox24 using fun v => exists_elementary_shear hDataZ hNonzero hz (N v)
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D (S.K Z w)
  obtain ⟨seq2, truncation, height, -, hTruncateBound⟩ := rep.truncate2 a
  let D : ℕ → LocalModels.Data2 S.A.M k := fun i =>
    { g := fun v => intMatrixCast ℚ (branchSpace (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_first_rows_independent := fun v v' h => by simpa [intMatrixCast] using hN.ne h.symm
      z := fun v => g v i • seq2 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => FiltrationApproximation.isIntegerStep_modularAction (hTruncateBound i) (g v i) }
  let E : ℕ → ArithmeticModel.IntegralSupportData S.A k := fun i =>
    { D i with
      mappedLift := fun v => branchSpace (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (truncation.1.fin i).modularAction (g v i)
      H := Finset.univ.sup fun v => matrixHeight (branchSpace (N v))
      bound := fun v => Finset.le_sup (f := fun v => matrixHeight (branchSpace (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, hOne4, hApprox24, seq2, truncation, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace ShearSupportWitness
variable {S} (F : S.ShearSupportWitness Z α γ w k N a)

private theorem rep_orbit (v : Fin k) : S.DegreeCompatible (fun i => (F.E i).z v) (F.g v • S.truncate2 a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.modularAction (F.g v)).1

private theorem to_classWord : AdmissibleFamily S F.E N F.H (k * (2 * a + 1)) where
  mappedLift := F.mappedLift
  adm v := (F.rep_orbit v).1
  range := (eventually_ceil_mul_lambda_le S (2 * a)).mono fun i hi => by
    simp only [LocalModels.Data2.degree2, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  H_eq_map_weight := F.H_eq_map_weight

private theorem models_orbit (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {E} (hE : R.PrimePowerApproximation Z E) (v : Fin k) :
    S.IntegralChangeOfBasis (F.g v • S.K Z w) (integerShearFrame S E α γ w (N v)) := by
  rw [S.smul_combination Z _ w fun δ => ⟨_, hDataZ.coordinate2 δ⟩]
  exact S.combination_integralChange (fun δ => ⟨_, (hDataZ.smul (F.g v)).coordinate2 δ⟩)
    ((rep_update_integer_shear hE hNonzero (N v)).of_small_disagreement fun δ => (F.hApprox24 v δ).symm) w

private theorem tendsto_sum_dist_reduce (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {E} (hE : R.PrimePowerApproximation Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.restrictValue p.2 ((F.E p.1).z v)) (integerShearFrame S E α γ w (N v) p)) /
        S.lam p.1) R.indexedPrimeFilter
      (𝓝 (k * dist (S.K Z w) (S.truncate2 a (S.K Z w)))) := by
  have hSumEstimate4 : ∀ v, Tendsto (fun p => dist (S.A.restrictValue p.2 ((F.E p.1).z v))
      (integerShearFrame S E α γ w (N v) p) / S.lam p.1)
      R.indexedPrimeFilter (𝓝 (dist (S.K Z w) (S.truncate2 a (S.K Z w)))) := fun v =>
    ((S.exists_geometric_base_change.dist_action_action (F.g v) _ _).trans (dist_comm _ _)) ▸
      (reduction_rep_of_representative (F.rep_orbit v)).tendsto_dist_ultraproduct (F.models_orbit hDataZ hNonzero hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => hSumEstimate4 v

private theorem tendsto_sum_norm_reduce : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, MetricCone.norm2 (S.A.restrictValue p.2 ((F.E p.1).z v))) / S.lam p.1) R.indexedPrimeFilter (𝓝 (k *
        norm2 (S.truncate2 a (S.K Z w)))) := by
  have hSumEstimate4 : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => MetricCone.norm2 (S.A.restrictValue p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.indexedPrimeFilter (𝓝 (norm2 (S.truncate2 a (S.K Z w)))) := fun v => by
    rw [norm2, ← S.exists_geometric_base_change.dist_action_action (F.g v), S.exists_geometric_base_change.action_zero]
    exact (reduction_rep_of_representative (F.rep_orbit v)).tendsto_scaled_norm
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => hSumEstimate4 v
end ShearSupportWitness

theorem coprime_combination_bound (hn : 0 < R.n) (F : S.ShearSupportWitness Z α γ w k N a)
    (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : IntegerSequence) (h₁ : R.ExpBounded s₁) (h₂ : R.ExpBounded s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ levelProfile, R.BoxLaw (s₂ • Z α + s₁ • Z γ) levelProfile) :
    let z₀ := S.K Z w
    let dist3 := dist z₀ (S.truncate2 a z₀)
    let m := mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (s₁ i, s₂ i)) ∧ LocalModels.IsIntegerStep (y i) (F.E i).degree2) ∧
      k * norm2 z₀ ^ 2 - m - k * dist3 * norm2 z₀ ≤ norm2 x * norm2 z₀ ∧ norm2 x ≤ k * norm2 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ dist3 + √(2 * m / k) := by
  intro z₀ dist3 m
  have unit := hs.mono fun _ hi => hi.1
  have hFibreProperties := HeightModel.StructuralData.of_joint_box_law hDataZ
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness hDataZ.1 hFibreProperties.2
  obtain ⟨x, y, rep, fibre⟩ := F.to_classWord.exists_point_of_approx h₁ h₂ hs
  have hx := F.to_classWord.reduce2 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.IntegralChangeOfBasis _ (linearUpdateFrame S E α γ w s₁ s₂) := S.combination_integralChange
      (hFibreProperties.shearMatrix hNonzero h₂ unit hL).1 (hE.shearMatrix hNonzero h₂ unit) w
  have norm : norm2 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = norm2 z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum]
    exact (S.exists_geometric_base_change.gram_combination_eq_sum (hFibreProperties.shearMatrix hNonzero h₂
        unit hL) w w).trans (S.exists_geometric_base_change.gram_combination_eq_sum hFibreProperties w w).symm
  have hPairEstimate := eventually_eval_dist_and_norm_le S hN (fun v p => S.A.restrictValue p.2 ((F.E p.1).z v)) (fun v =>
      integerShearFrame S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, hUpper⟩ := exists_extension_preserving_asymp hk hx hz (hPairEstimate.mono fun _ hp =>
      hp.1) (F.tendsto_sum_dist_reduce hDataZ hNonzero hE)
    (by simpa only [← sub_div] using (tendsto_mass S fun j => w (α, j)).sub (tendsto_mass S fun j => w (γ, j)))
    (eventually_shear_eval_norm_le S w hE hNonzero hN h₂ unit) (eventually_shear_eval_gram_lower S w hn hE hNonzero hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, hUpper⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (GramCone.abs_inner_le_norm_mul_norm _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_scaled_norm F.tendsto_sum_norm_reduce (hPairEstimate.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.norm_truncate_le a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
