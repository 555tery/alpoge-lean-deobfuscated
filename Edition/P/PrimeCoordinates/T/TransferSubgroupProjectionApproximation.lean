/- Reading edition
Controls sampling error and approximates finite subgroup projections by rational elements
whose degrees increase by at most λ raised to the power 30c + 17.
-/

module
public import P.PrimeCoordinates.R.RationalApproxUnderPrimeReduction
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.R.RationalApproximationAndReductionTransfer
public import P.PrimeCoordinates.F.FiniteStabilizerProjectionLifts

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
variable [ArithmeticCore.canTransfer.logT]
open MetricCone CompleteCATZeroSpace
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X]
end Cone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}
private theorem scaled_sampling_error_le {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hLPos : 0 < l := by linarith
  have hNPos : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.ArithmeticCore.canTransfer.exists_rat_subgroupProj_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.canTransfer.Control (C : ℝ)] (hExp3 : 30 * c + 19 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (S : Subgroup RenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupProj S v) ≤ 2 * s.invLambdaPow c ∧
      ForMostGoodPrimes (2 * s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => dist (A.restrictValue p.1 w) (subgroupProj S (A.restrictValue p.1 v)) ≤ 2 * s.invLambdaPow c) := by
  obtain ⟨C', hCPrime, hC'⟩ := ArithmeticCore.canTransfer.exists_rat_approx_boxAverage hA h₀ (5 * c + 2) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    ArithmeticCore.canTransfer.eventually_le_lambda 3 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hWitness hR hB
  clear hExp3 hCPrime
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hNormVLeR : norm2 v ≤ R := (hWitness.range.norm_le_of_boundedBy A.mass).1
  have small := scaled_sampling_error_le hl ((normOf_nonneg v).trans hNormVLeR) hR low
  have hInvLambdaPowLeOne : s.invLambdaPow c ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le c)
  have hInvLambdaPowLe : s.invLambdaPow (5 * c + 2) ≤ s.invLambdaPow c := anti (by omega)
  obtain ⟨θ, hθ, hThetaCondition⟩ := ForMostGoodPrimes.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (boxAverage (orbitSample θ v) N) (subgroupProj S v) ^ 2)
    (fun θ p => dist (boxAverage (orbitSample θ (A.restrictValue p.1 v)) N) (subgroupProj S (A.restrictValue p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expected_sq_dist_orbit_average_le S hNormVLeR hN) (pos c)
    (ForMostGoodPrimes.of_forall2 le_rfl fun p => expected_sq_dist_orbit_average_le S ((degree_reduce p.1 v).2.trans_le hNormVLeR) hN)
  have rat : ∀ i < N, IsRat d (orbitSample θ v i) R B := fun i hi => by
    rw [orbitSample, dite_eq_left hi]
    exact hWitness.g hA _
  obtain ⟨w, hw, hMeanApprox, hMeanBound⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanBound.conj2 hThetaCondition).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (boxAverage (orbitSample θ v) N) (subgroupProj S v) ≤ s.invLambdaPow c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hInvLambdaPowLeOne).trans small))
    linarith [dist_triangle w (boxAverage (orbitSample θ v) N) (subgroupProj S v)]
  · simp only [reduce_orbitSample] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.restrictValue p.1 w) (boxAverage (orbitSample θ (A.restrictValue p.1 v)) N) (subgroupProj S (A.restrictValue p.1 v))]
end AuxiliaryTheory.PrimeCoordinates.Lift
