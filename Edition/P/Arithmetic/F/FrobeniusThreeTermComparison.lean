/- Reading edition
Develops a three-term estimate for distinct coordinates with interlacing tails, proves
invertibility modulo prime powers, and assembles the resulting comparison statement.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies
import P.PrimeCoordinates.T.ThreePointGenericFiberLifts
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.F.FiltrationTruncationGeometry

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.ThreeTermComparison
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem three_term_comparison_of_reduction_bound (hCoordUpdate2 : modApproxCoordinateUpdate) (hTransfer48 : modApproxTransferByDisagreement) (offsetBound3 : disagreementSymmetry) (hCA : PrimePowerCombinationApproximation)
    {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hPminLarge : 2 * k + 8 ≤ S.pmin)
    (hint : InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)))
    (hDistLe33 : ∀ (g : finiteRenamingGroup) E, ModApprox ((P : ℕ) ^ n) (renameFamily2 g Z) E p →
        dist (A.restrictValue P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hDistLe17 : dist (A.restrictValue P (F.eval2 s)) (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P
        (fun v => residueProjectivePoint (N v : ZMod P))
        (fun v => A.restrictValue P (F.E.z v)) (residueProjectivePoint ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : ModApprox ((P : ℕ) ^ n) Z E (p - π')) :
    let updatedE := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm2 (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) + S.rhoRight2 k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ pairing2 (A.restrictValue P (F.eval2 s)) (S.ζ P updatedE a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.restrictValue P (F.eval2 s)) (S.ζ P updatedE a) ≤ δ / k + √(2 * μ / k) ∧
      norm2 (A.restrictValue P (F.eval2 s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.restrictValue P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := hCoordUpdate2 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := hTransfer48 ((P : ℕ) ^ n) _ (renameFamily2 (F.g v) Z) _ (p - π') π' h1 (offsetBound3 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := hDistLe33 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.component2 v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.rhoRight2 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.restrictValue P (F.E.z v)) (A.restrictValue P (F.eval2 s))
    (S.scheme_tensor_admissible P hP) (S.finalCost P hP α γ a k hαγ hint hPminLarge) hn hαγ hk hE.1 hinj hnd hu hDistLe17

theorem is_unit_int_cast_prime_pow_of_not_dvd (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩

theorem three_term_comparison_of_estimates : FiberComparisonOfIntermediateBounds := by
  intro hV hW hR _ _ _ _ hCA hRF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTransfer48, -, -, hCoordUpdate2, exists_lift3, -,
      offsetBound3, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hCover, -, hWProp, -⟩ := hW
  obtain ⟨-, -, -, -, -, hRAux, -, -, -, hRBound, -, -, hRSpec, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hParams _ hrep hint hk hpPow hMod hT
  obtain ⟨hPminLarge, hpPowSpec⟩ := hpPow
  intro δ μ m'
  have h1 := hRSpec S Z (fun P E => S.ζ P E a) y e p m hrep (hRBound S a).1 hParams
  have h2 := hRF F S s T hMod hpPowSpec hT
  obtain ⟨B, hB, hBControl2⟩ := hCover S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP hBControl E' hEPrimeSpec => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨hDistLe33, hnd, hinj, -, hDistLe17⟩ := hBControl2 P hP hBControl
    obtain ⟨E, hE, rfl⟩ := exists_lift3 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (is_unit_int_cast_prime_pow_of_not_dvd P n s.2 hnd) hEPrimeSpec
    have hc := three_term_comparison_of_reduction_bound hCoordUpdate2 hTransfer48 offsetBound3 hCA F S s a e p P hP hn hαγ hk hPminLarge hint hDistLe33 hnd hinj
        hDistLe17 E hE
    dsimp only at hc
    show dist (A.restrictValue P ((k : ℝ≥0)⁻¹ • F.eval2 s)) _ ≤ _
    rw [ArithmeticModel.reduce_smul]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨hDistLe33, hnd, hinj, -, hDistLe17⟩, E, hE⟩ :=
      hWProp S _ _ (hCover S _ _ _ _ ⟨B, hB', hBControl2⟩ hF) hcard
    have hc := three_term_comparison_of_reduction_bound hCoordUpdate2 hTransfer48 offsetBound3 hCA F S s a e p P hP hn hαγ hk hPminLarge hint hDistLe33 hnd hinj
        hDistLe17 E hE
    dsimp only at hc
    obtain ⟨c1, -, hc1Spec⟩ := hc
    have hPartial := (hCoordUpdate2 _ Z E (p - π') α γ s.2 s.1 hE hαγ (is_unit_int_cast_prime_pow_of_not_dvd P n s.2 hnd)).1
    obtain ⟨updatedE, hTagsEq⟩ : ∃ updatedE, updatedE = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hTagsEq] at hPartial c1
    have hr : norm2 (S.ζ P E a) = weightDist S a 0 := (hRAux S P E a a hP hE.1).2.1
    have hrs := (hRAux S P _ a a hP hPartial).2.1
    have hIntegralZero := (S.scheme_tensor_admissible P hP).mean _ a hPartial
    have hip := Filtration2.inner_truncation (L := (A.res P).M.Sub Unit) (A.res P).mass (A.restrictValue P (F.eval2 s))
        (S.ζ P updatedE a)
    rw [hIntegralZero, mul_zero, sub_zero] at hip
    have e2 : norm2 (A.restrictValue P (F.eval2 s)).center2 = norm2 (F.eval2 s).center2 := by
      rw [← PrimeCoordinates.Lift.reduce_centered, ArithmeticModel.norm_reduce]
    rw [hr] at c1 hc1Spec
    refine ⟨c1.trans ?_, (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (Filtration2.norm_truncation_le (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (normOf_nonneg _)
    · rw [← ArithmeticModel.norm_reduce P (F.eval2 s)]
      exact hc1Spec

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.ThreeTermComparison
