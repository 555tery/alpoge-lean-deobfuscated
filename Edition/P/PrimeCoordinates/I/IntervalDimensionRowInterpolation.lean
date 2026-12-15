/- Reading edition
Defines an interval dimension model and derives order, Gram, translation invariance, and
Gaussian moment estimates for interpolated rows lifted to a common modulus.
-/

module

public import P.PrimeCoordinates.I.IteratedGrowthFunctionLifts
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.PrimeCoordinates.W.WindowLiftMixingAndThreeNodeCut

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def mixRows {n : ℕ} (x y : LevelFunction W n) (α : ℝ≥0) : LevelFunction W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev LevelFunction.mul {n : ℕ} (c : ℝ≥0) (x : LevelFunction W n) : LevelFunction W n := fun E => c • x E

structure IntervalDimensionModel (D : WeightedSupportSystem W) (n : ℕ) (η l : ℝ) where
  G : ℕ → LevelFunction W n
  f : ℕ → LevelFunction W n
  q : ℕ → LevelFunction W n
  generator_zero_level : ∀ E, G 0 E = 0
  up_symmetric : ∀ j ≤ n, EquivariantPolarFamily (G j)
  G_eq_of_congr : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  generator_unit_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → G j (fun ω => β * E ω) = G j E
  generator_mono : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  generator_le_smul_partition : ∀ j ≤ n, Le (G j) (partitionValue W)
  gram_partition_generator : ∀ j ≤ n, ∀ E, Uniform2 E → pairing2 (partitionValue W E) (G j E) = j * dyadicScale η ∧ norm2 (G j E) ^ 2 = j * dyadicScale η
  generator_controlled_by_digit_sum : ∀ j ≤ n, ∀ E, Uniform2 E →
    ControlledApprox (prefixPartitionSum W n E) (G j E) (weightedDigitConeSum D n (fun i => if i < j then windowIndicator η l else 0) E)
  shiftAdd : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  prepend_digit_symmetric : ∀ j < n, EquivariantPolarFamily (f j)
  prepend_digit_le_partition : ∀ j < n, Le (f j) (partitionValue W)
  f_norm_sq_eq : ∀ j < n, ∀ E, Uniform2 E → norm2 (f j E) ^ 2 = Real.log p + j * dyadicScale η
  fCongr : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  prepend_digit_flat : ∀ j < n, Le (f j) (f j)
  prepend_box_up_shear_invariant : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  stepLe : ∀ j < n, Le (G (j + 1)) (f j)
  q_equivariant : ∀ j < n, EquivariantPolarFamily (q j)
  qCongr : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  unitInvariant : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, Uniform2 E → q j (fun ω => β * E ω) = q j E
  qLe : ∀ j < n, Le (q j) (q j)
  q_le_integrated_column_dimension : ∀ j < n, Le (q j) fun E => upperThreshold η l • partitionValue W E
  q_norm_le : ∀ j < n, ∀ E, Uniform2 E → norm2 (q j E) ≤ 2 * l * √(n + 1)
  prime_shift_invariant : ∀ j < n, ∀ L L', Uniform2 (pair2 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ upperThreshold η l • G j L' = q j L ⊞₂ upperThreshold η l • G j L'
  equivariant_polar_family_of_weights : ∀ j < n, ∀ α ≤ 1, EquivariantPolarFamily (mixRows (G j) (G (j + 1)) α) ∧ Le (mixRows (G j) (G (j + 1)) α) (partitionValue W) ∧
    Le (G j) (mixRows (G j) (G (j + 1)) α)
  gram_mix_rows : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, Uniform2 E →
    pairing2 (mixRows (G j) (G (j + 1)) α E) (mixRows (G j) (G (j + 1)) α' E) = (j + α * α') * dyadicScale η
  mix_rows_shift_add : ∀ j < n, ∀ α ≤ 1, ∀ L L', Uniform2 (pair2 L L') →
    mixRows (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = mixRows (G j) (G (j + 1)) α L ⊞₂ G j L'
  gaussian_moments_and_box : ∀ j < n, ∀ α ≤ 1, ∀ E E', Uniform2 (pair2 E E') → HasGaussianMoments (mixRows (G j) (G (j + 1)) α E) ∧ HasGaussianMoments (q j E) ∧
    HasGaussianMoments (mixRows (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasGaussianMoments (q j E ⊞₂ upperThreshold η l • G j E')
  endpoint_row_pair_estimate : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, Uniform2 (pair2 E₁ E₂) →
    let X := component2 (LevelFunction.mul l.toNNReal x) (LevelFunction.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧
    cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) = component2 (q j) (LevelFunction.mul (upperThreshold η l) (G j)) E₁ E₂ (6 : ZMod p)
  scaled_q_approximation : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → EquivariantPolarFamily (meet2 W l.toNNReal (LevelFunction.mul ρ (q j))) ∧ ∀ E, Uniform2 E →
    dist (meet2 W l.toNNReal (LevelFunction.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  stabilizerProj_eq_smul_prepend_up2 : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E E') →
    stabilizerProj E (c • partitionValue W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  mix_rows_large_set_estimate : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) →
    2 * Real.exp (dyadicScale η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s)
      (component2 (mixRows (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (mixRows (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * dyadicScale η) / C.card
  three_point_set_estimate : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Uniform2 (pair2 E₁ E₂) → 3 ≤ C.card →
    let Φ := component2 (q j) (LevelFunction.mul (upperThreshold η l) (G j)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η)

open RowInterpolation in
private theorem OrderedLevels.le_up_of_le [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) (T : OrderedLevels D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact RowInterpolation.le_up_of_le hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := RowInterpolation.le_up_of_le hn ((O.lift_up_zero h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_up i.le_succ hn] at step
    exact Le.trans (symmetric_up2 (hi.trans hi') (T.good j).symmetric2).eqv (symmetric_up2 hi' (T.good i).symmetric2)
      (symmetric_up2 hn (T.good (i + 1)).symmetric2).eqv (ih hi') step
namespace RowInterpolation
variable {j n : ℕ}
private theorem mix_rows_up (x y : LevelFunction W j) (α : ℝ≥0) : mixRows (x.up n) (y.up n) α = (mixRows x y α).up n := rfl
private theorem mul_up (c : ℝ≥0) (x : LevelFunction W j) : LevelFunction.mul c (x.up n) = (LevelFunction.mul c x).up n := rfl

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j} {O : GrowthActionCompatibility D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
  (hj : j + 1 ≤ n) {G' q x : LevelFunction W (j + 1)} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
include h hG hj
private theorem lift_up_shift_add {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_up j.le_succ hj G]
  exact up_prime_shift_invariant (y := LevelFunction.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem lift_up_gaussian_moments {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Uniform2 (pair2 E₁ E₂)) :
    HasGaussianMoments (x.up n E₁) ∧ HasGaussianMoments (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_up j.le_succ hj G]
  exact hx.gaussian_moments_and_box h hG (O.lift_smul_up_zero h hG ϱ) (nondegenerate_pair_reduce hj hj hE)
private theorem exists_lift_mix_rows (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowIndicator η l) x ∧ mixRows (G.up n) (G'.up n) α = x.up n :=
  ⟨_, lift_mix_window h hG hG' hα, by rw [← up_up j.le_succ hj G, mix_rows_up]; rfl⟩

variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (upperThreshold η l) (energy η l) q)
section Parameters
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem equivariant_polar_family_of_weights : EquivariantPolarFamily (mixRows (G.up n) (G'.up n) α) ∧ Le (mixRows (G.up n) (G'.up n) α) (partitionValue W) ∧
    Le (G.up n) (mixRows (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := exists_lift_mix_rows h hG hj hG' hα
  rw [e, ← up_up j.le_succ hj G]
  exact ⟨symmetric_up2 hj hx.symmetric2, up_le_partition hj hx.symmetric2.eqv (by simpa only [one_smul] using hx.le),
    le_up_of_le hj ((O.lift_up_zero h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem gram_mix_rows (hα' : α' ≤ 1) (hE : Uniform2 E₁) :
    pairing2 (mixRows (G.up n) (G'.up n) α E₁) (mixRows (G.up n) (G'.up n) α' E₁) = (j + α * α') * dyadicScale η := by
  rw [← up_up j.le_succ hj G]
  exact gram_mix_window_lifts h hG hG' hα hα' (nondegenerate_reduce hj hE)
private theorem mix_rows_shift_add (hE : Uniform2 (pair2 E₁ E₂)) :
    mixRows (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := exists_lift_mix_rows h hG hj hG' hα
  simpa only [one_smul, e] using lift_up_shift_add h hG hj hx hE
include hq in
private theorem gaussian_moments_and_box (hE : Uniform2 (pair2 E₁ E₂)) : HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁) ∧ HasGaussianMoments (q.up n E₁) ∧
    HasGaussianMoments (mixRows (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ HasGaussianMoments (q.up n E₁ ⊞₂ upperThreshold η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := exists_lift_mix_rows h hG hj hG' hα
  have sub := lift_up_gaussian_moments h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (lift_up_gaussian_moments h hG hj hq hE).1, sub.2, (lift_up_gaussian_moments h hG hj hq hE).2⟩
private theorem mix_rows_large_set_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂))
    (hC : 2 * Real.exp (dyadicScale η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • component2 (mixRows (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    norm2 (fibreInterp p C x s) ^ 2 = C.card ^ 2 * norm2 (x s) ^ 2 - 2 * C.card * α * lo η l * (upperWindow η l - lo η l) +
      (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (fibreInterp p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibreInterp p C x s) (component2 (mixRows (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (mixRows (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * dyadicScale η) / C.card := by
  rw [← up_up j.le_succ hj G, mix_rows_up, mix_rows_up, mix_rows_up, shiftedStep_up hj, shiftedStep_up hj]
  exact hG'.lift_levelStep_bound h hG (nondegenerate_pair_reduce hj hj hE) C hα hC s
end Parameters

include hq
include hG' in
private theorem endpoint_row_pair_estimate {x : LevelFunction W n} (hx : x = (prependDigit G).up n ∨ x = G'.up n) (hE : Uniform2 (pair2 E₁ E₂)) :
    let X := component2 (LevelFunction.mul l.toNNReal x) (LevelFunction.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : SampleDomain → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair2 E₁ E₂) Z → (∀ v ∈ C, Invariant2 Z (y v)) →
      fibreInterp p C (fun v => X v ⊞₂ y v) s = fibreInterp p C X s ⊞₂ fibreInterp p C y s) ∧
    InFixedPolar (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) ∧ cut2 W (doubleLowerThreshold η l) (fibreInterp p (zeroTwoThreePoints p) X (6 : ZMod p)) =
      component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : LevelFunction W (j + 1), x = x'.up n ∧ (x' = prependDigit G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := exists_indicator_lift_of_scaled_row h hG hG' hx'
  have u := nondegenerate_pair_reduce hj hj hE
  have low : determinedBy (pair2 (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂)) (pair2 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (reduce2 p (j + 1) a.1, reduce2 p (j + 1) a.2)) e
  rw [← up_up j.le_succ hj G, mul_up _ x', mul_up l.toNNReal (G.up _), mul_up (upperThreshold η l), shiftedStep_up hj, shiftedStep_up hj]
  exact ⟨fun Z y C s hLiftCondition hy => lift.fibreInterp_add_fixed h hG u C (hLiftCondition.mono low fun _ _ e => e) y hy s, three_node_interp_polar_and_cut h hG hq hS hA lift u⟩
private theorem scaled_q_approximation {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (controlled_approx_of_same_point : ∀ L, Uniform2 L →
      dist (meet2 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    EquivariantPolarFamily (meet2 W l.toNNReal (LevelFunction.mul ρ (q.up n))) ∧ ∀ E, Uniform2 E →
      dist (meet2 W l.toNNReal (LevelFunction.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (LevelFunction.mul ρ q) := hq.symmetric2.eqv.smul ρ
  rw [mul_up]
  refine ⟨⟨projected_shift_equivariant (eqv.comp (balanced_reduce hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [scaled_operator_up hj eqv _ hE]
  exacts [(O.lift_scaled_energy h hG hq hρ).symmetric2.outputNode _ (nondegenerate_reduce hj hE), controlled_approx_of_same_point _ (nondegenerate_reduce hj hE)]
private theorem three_point_set_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : Uniform2 (pair2 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := component2 (q.up n) (LevelFunction.mul (upperThreshold η l) (G.up n)) E₁ E₂
    dist (fibreInterp p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(dyadicScale η) := by
  rw [← up_up j.le_succ hj G, mul_up, shiftedStep_up hj]
  exact hq.dist_fibreInterp_card_smul_le h hG (nondegenerate_pair_reduce hj hj hE) C hC s
end RowInterpolation

end AuxiliaryTheory.PrimeCoordinates
