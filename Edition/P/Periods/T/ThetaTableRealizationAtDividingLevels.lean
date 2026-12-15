/- Reading edition
Expresses theta values at a dividing level through scaled finite sums and derives a theta
value table from the interpolation criterion.
-/

import P.Periods.A.AnalyticThetaConjugationAndDescent
import P.Periods.F.FiniteThetaTranslationIdentities
import P.Periods.T.ThetaCriterionWithExponentialRoots

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

variable {g N M s k : ℕ}

theorem congr_iff_exists_smul_shift {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : ModEqPair q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem theta_level_le_certificate_denom (g : ℕ) (hk : 2 ≤ k) : reductionConstant g ≤ certificateDenominator g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g :=
    (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc reductionConstant g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [reductionConstant, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [certificateDenominator, relationDegree2, mul_pow (g + 1)]
        ring

theorem isPrimitiveRoot_iff_exists_embedding2 [NeZero M] {ζ : AlgebraicClosureRat} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicClosureRat →+* ℂ, e ζ = expPiI (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (expPiI (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [expPiI]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureRat := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem torsionValue_eq_twistedThetaSum (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodMatrix Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : BoundedCoordinatePair (Fin g) N) :
    thetaCoordinate2 N Ω (scaledLatticePoint M l) b = twistedThetaSum2 (expPiI (1 / M ^ 2)) (thetaNullValue M Ω) l
      ((M / N) • integerRepresentatives b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [twistedThetaSum_eq_translate _ _ hM h, theta_coord_eq_translate h, torsion_point_eq_inv_smul_lattice,
    Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    scaledLatticePoint.eq_1 _ (_ • _), lattice_cast_zsmul, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv,
      inv_mul_cancel_right₀ j₀]

theorem ThetaInterpolationCriterion.isThetaValueTable (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R]
    [DecidableEq R]
    {φ : R →+* AlgebraicClosureRat} (hφ : Function.Injective φ) {ζ : R} {y : BoundedCoordinatePair (Fin g) M →
      R} (h : ThetaInterpolationCriterion ζ y) :
    RealizesTorsionThetaTable (N := N) (M := M) (s := s) fun l b =>
      φ (twistedThetaSum2 ζ y (integerRepresentatives l) ((M / N) • integerRepresentatives b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := isPrimitiveRoot_iff_exists_embedding2.1 ((h.isPrimitiveRoot hM).map_of_injective hφ)
  obtain ⟨Ω, hPeriod12, κ, hNonzero55, hκ⟩ := (thetaNull_iff_exists_periodMatrix hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, hPeriod12, hNonzero55, fun l b => ?_⟩
  rw [torsionValue_eq_twistedThetaSum hM hN hPeriod12, hκ, twistedThetaSum_smul2, ← he]
  exact congrArg _ (map_twistedThetaSum2 _ _ (e.comp φ) ζ y).symm

theorem isThetaValueTable_of_thetaNull [DecidableEq AlgebraicClosureRat] (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M)
    (hs : M ≤ s)
    {w : BoundedCoordinatePair (Fin g) s → BoundedCoordinatePair (Fin g) N → AlgebraicClosureRat} (h : RealizesTorsionThetaTable (M := M) w) :
      ∃ (ζ : AlgebraicClosureRat) (y : BoundedCoordinatePair (Fin g) M → AlgebraicClosureRat),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ ThetaInterpolationCriterion ζ y ∧
        ∀ l b, w l b = twistedThetaSum2 ζ y (integerRepresentatives l) ((M / N) • integerRepresentatives b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, hPeriod12, hNonzero55, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = expPiI (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicClosureRat (2 * M ^ 2)
    obtain ⟨e', heBound2⟩ := isPrimitiveRoot_iff_exists_embedding2.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (heBound2 ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : BoundedCoordinatePair (Fin g) M) : AlgebraicClosureRat :=
    w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : thetaNullValue M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [theta_coord_eq_translate hPeriod12, show boundedToRealPair (0 : BoundedCoordinatePair (Fin g) N) = 0 by
      ext <;> simp [boundedToRealPair], twisted_translate_zero, thetaNullValue,
        torsion_point_eq_inv_smul_lattice]
    rfl
  refine ⟨ζ, y, (isPrimitiveRoot_iff_exists_embedding2.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (thetaNull_iff_exists_periodMatrix hL h₄ e.injective hζ).2 ⟨Ω, hPeriod12, κ, hNonzero55, hy⟩, fun l b =>
      e.injective (mul_left_cancel₀ hNonzero55 ?_)⟩
  rw [← h, torsionValue_eq_twistedThetaSum hM hN hPeriod12, hy, twistedThetaSum_smul2, map_twistedThetaSum2, hζ]

end Reduction24.PeriodEncodingEnumeration
