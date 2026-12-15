/- Reading edition
Proves convergence of normalized triple norms for compatible representatives and bounds
differences of their limits by the sum of the three coordinate distances.
-/

module

public import P.Auxiliary.S.ShearSupportWitnessAndLimits
import P.Auxiliary.H.HeightComparisonAlgebraAndSlopes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem busemannSlope_lower_bound (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) z (α γ : σ) w (𝔭 : Place2), α ≠ γ →
    R.JointBoxLaw Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.withinBounds R →
    InterlacingTails (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm2 (S.K Z w) ^ 2 - (mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.exists_geometric_base_change.busemannSlope 𝔭 x
            (S.exists_geometric_base_change.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hPrimeData hZMem hz hGamma hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
    linarith [Real.log_nonneg hIndexJ]
  set m := mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.truncate2 a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendsto_truncate2 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * norm2 (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, controlled_approx_of_same_point, quadratic_budget_ineq⟩ :=
      LocalHeightComparison.exists_power_series_correction (S := S) hn hPrimeData hZMem hz' hGamma hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) quadratic_budget_ineq⟩

private theorem exists_integerStep_triple_entry {x y z : S.A.M.F} (hx : ∃ ρ, LocalModels.IsIntegerStep x ρ) (hy : ∃ ρ,
    LocalModels.IsIntegerStep y ρ)
    (hz : ∃ ρ, LocalModels.IsIntegerStep z ρ) (v : Fin 3) : ∃ ρ, LocalModels.IsIntegerStep (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem DegreeCompatible.exists_integer_step {x : S.ambientCone} {y} (h : S.DegreeCompatible y x) (i :
    ℕ) : ∃ ρ, LocalModels.IsIntegerStep (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem normalized_triple_norm_bounds {x y z u v w : S.ambientCone} {x' y' z' u' v' w'} (hx :
    S.DegreeCompatible x' x) (hy : S.DegreeCompatible y' y)
    (hz : S.DegreeCompatible z' z) (hu : S.DegreeCompatible u' u) (hWitness : S.DegreeCompatible v' v) (hw :
        S.DegreeCompatible w' w) (i : ℕ) :
    MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i - MetricCone.norm2 (S.degree_blockSum_ge (u' i)
        (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i ≤
      MetricCone.norm2 (x' i) / S.lam i + MetricCone.norm2 (y' i) / S.lam i + MetricCone.norm2 (z' i) / S.lam i := by
  have profile_le_add_abs := dist_and_norm_gluedFiber_le S.A.mass standardThreePoints_injective
      (S.exists_integerStep_triple_entry (DegreeCompatible.exists_integer_step S hx i)
      (DegreeCompatible.exists_integer_step S hy i) (DegreeCompatible.exists_integer_step S hz i))
    (S.exists_integerStep_triple_entry (DegreeCompatible.exists_integer_step S hu i)
        (DegreeCompatible.exists_integer_step S hWitness i) (DegreeCompatible.exists_integer_step S hw i)) (s :=
        (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at profile_le_add_abs
  have degree_blockSum_ge := dist_triangle (S.degree_blockSum_ge (x' i) (y' i) (z' i)) (S.degree_blockSum_ge (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 degree_blockSum_ge).trans profile_le_add_abs.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right profile_le_add_abs.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_normalized_triple_norm {x y z : S.ambientCone} {x' y' z'} (hx : S.DegreeCompatible x' x)
    (hy : S.DegreeCompatible y' y) (hz : S.DegreeCompatible z' z) :
    Tendsto (fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (exists_ultrafilter_limit R.U fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((DegreeCompatible.tendsto_scaled_norm hx).1.add (DegreeCompatible.tendsto_scaled_norm hy).1).add
      (DegreeCompatible.tendsto_scaled_norm hz).1
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := MetricCone.norm2 x + MetricCone.norm2 y + MetricCone.norm2 z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (MetricCone.normOf_nonneg _) (Nat.cast_nonneg _))]
  exact (normalized_triple_norm_bounds hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem triple_norm_ultralimit_sub_le {x y z u v w : S.ambientCone} {x' y' z' u' v' w'} (hx :
    S.DegreeCompatible x' x) (hy : S.DegreeCompatible y' y)
    (hz : S.DegreeCompatible z' z) (hu : S.DegreeCompatible u' u) (hWitness : S.DegreeCompatible v' v) (hw : S.DegreeCompatible w' w) :
    (exists_ultrafilter_limit R.U fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i) -
      (exists_ultrafilter_limit R.U fun i => MetricCone.norm2 (S.degree_blockSum_ge (u' i) (v' i) (w' i)) /
          S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_normalized_triple_norm hx hy hz).sub (tendsto_normalized_triple_norm hu hWitness hw))
    (((DegreeCompatible.tendsto_dist_ultraproduct hx hu).add (DegreeCompatible.tendsto_dist_ultraproduct hy hWitness)).add
        (DegreeCompatible.tendsto_dist_ultraproduct hz hw))
    fun i => (normalized_triple_norm_bounds hx hy hz hu hWitness hw i).1

theorem tendsto_tripleNormLimit {x y z : S.X} {x' y' z'} (hx : S.DegreeCompatible x' x.1) (hy :
    S.DegreeCompatible y' y.1) (hz : S.DegreeCompatible z' z.1) :
    Tendsto (fun i => MetricCone.norm2 (S.degree_blockSum_ge (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
        (𝓝 (S.tripleNormLimit x y z)) := by
  have le := triple_norm_ultralimit_sub_le hx hy hz (S.rep_spec2 x) (S.rep_spec2 y) (S.rep_spec2 z)
  have ge := triple_norm_ultralimit_sub_le (S.rep_spec2 x) (S.rep_spec2 y) (S.rep_spec2 z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [tripleNormLimit, le_antisymm ge le]
  exact tendsto_normalized_triple_norm hx hy hz
theorem tripleNormLimit_sub_le (x y z x' y' z' : S.X) : S.tripleNormLimit x y z - S.tripleNormLimit x' y' z' ≤
    dist x x' + dist y y' + dist z z' :=
  triple_norm_ultralimit_sub_le (S.rep_spec2 x) (S.rep_spec2 y) (S.rep_spec2 z) (S.rep_spec2 x') (S.rep_spec2 y') (S.rep_spec2 z')
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
