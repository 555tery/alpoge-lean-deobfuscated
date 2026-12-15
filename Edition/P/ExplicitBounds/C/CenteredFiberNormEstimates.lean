/- Reading edition
Uses reduction at suitable primes and interlacing tails to derive upper and weighted lower
bounds for the centered norm of an admissible fiber.
-/

import P.ExplicitBounds.P.PrimePowerCoordinateUpdateEstimates
import P.ExplicitBounds.F.FiberReductionAtSeparatedPrimes
import P.ExplicitBounds.F.FiltrationApproximationTransfer
import P.ExplicitBounds.T.TowerCombinationGeometry
import P.ExplicitBounds.T.TowerApproximationMetricBounds
import P.PrimeCoordinates.T.ThreePointGenericFiberLifts
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

def centeredFiberNormBounds : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.isFiniteBasic y → towerApproximation S Z a y e p m →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.bound2 ∧
        2 * H < S.bound2 → F.IsAdmissiblePair s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) + S.frameErrorBound k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.degreeBudget3 S / S.η + 2 * (k + 1) * T
    towerApproximation S (updateLinearCombination Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber2 s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', primeBlockLiftExistence S Z (p - π') m'' → m' + m'' < S.primeDivisors.card →
        k * coefficientDistance S a 0 ^ 2 - μ - δ * coefficientDistance S a 0 ≤ norm2 (F.fiber2 s).center2 * coefficientDistance S a 0 ∧
            norm2 (F.fiber2 s).center2 ≤ k * coefficientDistance S a 0 + δ

private theorem is_unit_zmod_prime_pow_of_not_dvd (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem fiber_estimates_at_good_prime {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.primeDivisors) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (hSizeLower5 : 2 * k + 8 ≤ S.bound2)
    (hint : InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)))
    (hReductionDist : ∀ (g : finiteRenamingGroup) E, NondegenerateModApprox ((P : ℕ) ^ n) (renameFamily g Z) E p →
      dist (A.restrictValue P (g • y)) (S.spanningFamily P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (hDistLe17 : dist (A.restrictValue P (F.fiber2 s)) (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P
      (fun v => residueProjectivePoint (N v : ZMod P)) (fun v => A.restrictValue P (F.nodeIntegralSupportData.z v))
        (residueProjectivePoint ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : NondegenerateModApprox ((P : ℕ) ^ n) Z E (p - π')) :
    let updatedFamily2 := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm2 (S.spanningFamily P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) +
      S.frameErrorBound k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ pairing2 (A.restrictValue P (F.fiber2 s)) (S.spanningFamily P updatedFamily2 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.restrictValue P (F.fiber2 s)) (S.spanningFamily P updatedFamily2 a) ≤ δ / k + √(2 * μ / k) ∧
      norm2 (A.restrictValue P (F.fiber2 s)) ≤ k * r + δ := by
  refine coordinate_update_estimates (P : ℕ) (A.res P) n (S.spanningFamily P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.hDependent P hP) (S.auxiliary_arithmetic_input P hP α γ a k hαγ hint hSizeLower5) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) hDistLe17
  have hApproxE := mod_approx_row_op _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have hBoundPi := mod_approx_of_coupled _ _ _ _ _ π' hApproxE (coupled_symm _ _ _ (F.translation_update v))
  rw [sub_add_cancel] at hBoundPi
  simpa only [Int.cast_one, one_mul, F.zEq] using hReductionDist (F.translation v) _ hBoundPi

theorem centered_fiber_norm_bounds : centeredFiberNormBounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hTwoKPair hadm hT
    δ μ m'
  obtain ⟨hSizeLower5, hKSpec⟩ := hTwoKPair
  obtain ⟨B, hB, hGood⟩ := all_but_few_and S _ _ _ _
    (approx_all_renamings S Z _ y e p m hrep (tower_frame_equivariance S a).1 hLoc)
    (fiber_reduction_prime_partition F S s T hadm hKSpec hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP hBControl E' hEPrime => ?_⟩, fun m'' hMLe hcard => ?_⟩
  · obtain ⟨hReductionDist, hnd, hinj, -, hDistLe17⟩ := hGood P hP hBControl
    obtain ⟨E, hE, rfl⟩ :=
      mod_approx_row_op_inv _ Z E' (p - π') α γ s.2 s.1 hαγ (is_unit_zmod_prime_pow_of_not_dvd P n
          hnd) hEPrime
    rw [ArithmeticModel.reduce_smul]
    exact (fiber_estimates_at_good_prime F S s a e p hP hn hαγ hk hSizeLower5 hint hReductionDist hnd hinj hDistLe17 E hE).2.1
  · obtain ⟨P, hP, ⟨hReductionDist, hnd, hinj, -, hDistLe17⟩, E, hE⟩ :=
      exists_of_all_but_few S _ _ (all_but_few_and S _ _ _ _ ⟨B, hB', hGood⟩ hMLe) hcard
    obtain ⟨hLower, -, hUpper⟩ :=
      fiber_estimates_at_good_prime F S s a e p hP hn hαγ hk hSizeLower5 hint hReductionDist hnd hinj hDistLe17 E hE
    have hApproxS := (mod_approx_row_op _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (is_unit_zmod_prime_pow_of_not_dvd P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = updatedFamily2 at hLower hApproxS
    rw [(tower_metric_identities S P E a a hP hE.1).2.1] at hLower hUpper
    refine ⟨hLower.trans ?_, (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass _).trans
      ((ArithmeticModel.norm_reduce P _).symm.trans_le hUpper)⟩
    rw [← (tower_metric_identities S P updatedFamily2 a a hP hApproxS).2.1, ← ArithmeticModel.norm_reduce P,
        PrimeCoordinates.Lift.reduce_centered]
    have hip := Filtration2.inner_truncation (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.restrictValue P (F.fiber2 s)) (S.spanningFamily P updatedFamily2 a)
    rw [(S.hDependent P hP).mean _ a hApproxS, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans
      (mul_le_mul_of_nonneg_left
        (Filtration2.norm_truncation_le (L := (A.res P).M.Sub Unit) (A.res P).mass _) (normOf_nonneg _)))

end ArithBounds.CoordinateTranslation
