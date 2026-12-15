/- Reading edition
Proves degree and step bounds under renaming and natural scaling, then combines
single-coordinate approximations into a filtration approximating a weighted tower
combination.
-/

import P.ExplicitBounds.F.FiltrationReductionEstimates
import P.ExplicitBounds.T.TowerCombinationGeometry
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeGenerationAndReduction
import P.ExplicitBounds.E.ExceptionalPrimeSetLaws
import P.ExplicitBounds.P.PowerHeightArithmetic
import P.ExplicitBounds.R.RenamingCouplingExistence

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

def integerStepRenaming : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (y : A.M.F) (R : ℕ) (g : finiteRenamingGroup), A.isFiniteBasic y →
      LocalModels.IsIntegerStep y R →
    A.isFiniteBasic (g • y) ∧ LocalModels.IsIntegerStep (g • y) R ∧ d.D (g • y) = d.D y

theorem integer_step_rename_degree : integerStepRenaming := fun d _ _ g hF hI =>
  ⟨hF.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hI g, d.D_modularAction g hF⟩

def integerStepNatScaling : Prop :=
  ∀ {A : ArithmeticModel} (d : DegreeTheory A) (y : A.M.F) (R k : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    A.isFiniteBasic ((k : ℝ≥0) • y) ∧ LocalModels.IsIntegerStep ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem integer_step_nat_smul_degree : integerStepNatScaling := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.D_smul_translate (k : ℝ≥0) 0 y
  rw [Filtration2.translate_zero] at h
  rw [h, NNReal.coe_natCast]

def singleCoordinateTowerApprox : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → ApproxUniform (Z α) (z α) π → S.scale3 + π + p ≤ 1 / 2 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (⌈(ξ : ℝ) * S.logPowerCutoff⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.inverseSqrtLogError) * ((j : ℕ) + 1) * S.κ * z α + S.degreeBudget) ∧
      ∀ P ∈ S.primeDivisors, ∀ E, NondegenerateModApprox ((P : ℕ) ^ n) Z E p →
        dist (A.restrictValue P y) (S.spanningFamily P E (Pi.single (α, j) ξ)) ≤ ξ * (S.logPowerBudget + S.entropyErrorBound
            (S.scale3 + π + p)) + 2

theorem exists_single_coordinate_tower_approx : singleCoordinateTowerApprox := by
  intro A d n S σ _ _ Z z π p α j ξ hz hDataZ hp
  obtain ⟨g, hg⟩ := exists_renaming_box_sample (Z α) (z α) π hDataZ (S.hSqLe15 _ hz)
  obtain ⟨fL, lL, hLift2, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, compatibility_of_successive_data, hApprox, ny, ly⟩ := FiltrationApproximation.exists_finite_approx_smul d
      (fL.modularAction g) ξ
  refine ⟨y, compatibility_of_successive_data, ly _ (FiltrationApproximation.isIntegerStep_modularAction lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.D_modularAction g fL] at hApprox
    exact hApprox.trans (mul_le_mul_of_nonneg_left hLift2 ξ.coe_nonneg)
  have hζ := S.hDependent P hP
  obtain ⟨E₀, hE2, hEZeroSpec⟩ := hL P hP
  have loc : Loc (PrimeCoordinates.centeredCoord (z α) 0) := ⟨_, PrimeCoordinates.centeredCoord_dependsOn_singleton (z α) 0⟩
  have hoff : FamilyDisagreementBound (renameFamily g
      fun _ : Unit => PrimeCoordinates.centeredCoord (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [FamilyDisagreementBound, renameFamily] using hg
  have hOff := mod_approx_of_coupled _ _ _ _ _ _ (mod_approx_rename _ _ _ _ hE2 (fun _ => loc) g) hoff
  have hLift := tower_entropy_bound S (fun _ : Unit => Z α) P (fun u => rename2 g (E₀ u))
    (E ∘ TaggedLimits.only α) (S.scale3 + π) p (Pi.single ((), j) 1) hP hOff
    (mod_approx_restrict _ _ _ _ hE (TaggedLimits.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.hEquivariant E₀ _ g hE2.1] at hLift
  have hSmulSingle : S.spanningFamily P E (Pi.single (α, j) ξ) = ξ • S.spanningFamily P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hDistLe17 : A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j)) =
      ξ • (A.res P).modularAction g (A.restrictValue P (S.lift (z α) j)) := by
    rw [ArithmeticModel.reduce_smul, ArithmeticModel.reduce_action]
  have hDistLe : dist (A.restrictValue P y) (A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j))) ≤ 2 :=
    ((ArithmeticModel.lipschitz_reduce P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).modularAction g (A.restrictValue P (S.lift (z α) j))) (g • S.spanningFamily P E₀ (Pi.single ((), j)
      1))
      ≤ S.logPowerBudget := by
    rwa [EquivariantModel.smul_eq_actOn, ((A.res P).isometry_actOn g).dist_eq]
  have hValLe7 : dist ((A.res P).modularAction g (A.restrictValue P (S.lift (z α) j))) (S.spanningFamily P E (Pi.single (α, j) 1))
      ≤ S.logPowerBudget + S.entropyErrorBound (S.scale3 + π + p) := by
    rw [TaggedLimits.zeta_single hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso hLift)
  calc dist (A.restrictValue P y) (S.spanningFamily P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.logPowerBudget + S.entropyErrorBound (S.scale3 + π + p)) := by
        refine (dist_triangle _ (A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j))) _).trans
          (add_le_add hDistLe ?_)
        rw [hDistLe17, hSmulSingle, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left hValLe7 ξ.coe_nonneg
    _ = ξ * (S.logPowerBudget + S.entropyErrorBound (S.scale3 + π + p)) + 2 := add_comm _ _

def weightedTowerApprox : Prop :=
  ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → IntRandomVariable) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ ApproxUniform (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.logPowerCutoff⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.quarterRootScale → S.scale3 + π + p ≤ 1 / 2 →
    ∃ y, A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ weightedErrorBound S z a ∧
      towerApproximation S Z a y
          ((∑ x, (a x : ℝ)) * (S.logPowerBudget + S.entropyErrorBound (S.scale3 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.stepApproximationError)) p
        (2 * weightedErrorBound S z a / S.η)

theorem exists_weighted_tower_approx : weightedTowerApprox := by
  intro A d n S σ _ _ Z z π p a r hDataZ hr hcard hπ
  choose y compatibility_of_successive_data ly hBound17 ry using fun x : σ × Fin n =>
    exists_single_coordinate_tower_approx S Z z π p x.1 x.2 (a x) (hDataZ x.1).1 (hDataZ x.1).2 hπ
  obtain ⟨Y, err, hErrBound, hY⟩ := ScaleAssembly.exists_sum_certificate d y S.hScaleBound29 (r :=
      r) S.hOneLeFloor compatibility_of_successive_data
    (fun x => (ly x).of_le2 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at hErrBound
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^
      2) ≤
      weightedErrorBound S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hBound17 x
    rw [weightedErrorBound]
    linarith
  obtain ⟨B, hB, hBound⟩ := all_but_few_of_weighted_sum S err (weightedErrorBound S z a) S.η
    hY.low_digit_sum_nonneg S.hWeightPos6 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.D_nonneg hY.fin]
  refine ⟨Y, hY.fin, hErrBound, ?_, B, hB, fun P hP hP2 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.hDependent P hP
  have hZero : S.spanningFamily P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have hDistLe17 := hY.red P (fun w => S.spanningFamily P E w) (fun x => Pi.single x (a x)) hZero
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at hDistLe17
  have hValLe7 : ∑ x, dist (A.restrictValue P (y x)) (S.spanningFamily P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.logPowerBudget + S.entropyErrorBound (S.scale3 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.quarterRootScale : ℝ) * err P) ≤ S.stepApproximationError :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hBound P hP hP2) (by positivity))
  calc dist (A.restrictValue P Y) (S.spanningFamily P E a) ≤ _ := hDistLe17
    _ ≤ _ := add_le_add hValLe7 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end ArithBounds.TowerApproximation2
