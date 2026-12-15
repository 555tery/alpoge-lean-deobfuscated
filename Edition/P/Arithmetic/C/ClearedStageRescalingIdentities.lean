/- Reading edition
Shows that evaluated denominator factors are units and uses complementary exponents to
derive the rescaling identities and initial coefficient formula for stage representatives.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses Indices2

namespace StageRescalingIdentities

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem indicatorExponent_le (i i' : FactorIndex s r φ) (n : ℕ) : of_single i n i' ≤ n := by
  unfold of_single; split_ifs <;> omega

theorem prod_pow_indicator (F : FactorIndex s r φ → R) (i : FactorIndex s r φ) (n : ℕ) :
    ∏ i', F i' ^ of_single i n i' = F i ^ n := by
  simp only [of_single, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem eval_ratio_mul_prod_eq_eval (hfe : ComplementaryPowerCancellation) (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R) (hE : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1)
    (k : FactorIndex s r φ → ℕ) (hk : ∀ i, k i ≤ weight13 g) (a : Poly 𝓛.γ s r φ) :
    E * evaluationHom2 c x (scaledPoly P 𝓛 g k a) * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ k i =
      evaluationHom2 c x a := by
  have hD : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [mul_comm, ← hE, exists_shift_large_norm_denominator, map_prod]
    simp only [map_pow]
  have h := hfe R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g) k E
    (evaluationHom2 c x a) hk hD
  rw [scaledPoly, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem isUnit_eval_stage_factor (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R) (hE : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1)
    (i : FactorIndex s r φ) : IsUnit (evaluationHom2 c x (stageFactorPoly P 𝓛 i)) := by
  have hu : IsUnit (evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [exists_shift_large_norm_denominator, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold weight13; positivity)).1 (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem stage_factor_unit_eq (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (a : Bool) :
    stageFactorPoly P 𝓛 (unitFactorIndex a) = exists_uniform_multiplier_of_lifts a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem stage_factor_coord_eq (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (l : Fin s ⊕ Fin r) :
    stageFactorPoly P 𝓛 (coordFactorIndex l) = coord2 l := rfl

end StageRescalingIdentities

open StageRescalingIdentities in
theorem stage_rescaling_identities : StageRescalingIdentities := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ weight13 g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold weight13; omega
  have key := eval_ratio_mul_prod_eq_eval hfe P 𝓛 g c x E hE
  refine ⟨by simp [clearedRepresentatives, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have k1_2 := key (of_single (unitFactorIndex (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (indicatorExponent_le _ i _).trans (by omega)) (shiftedCoordPoly P 𝓛 f l)
    have k2 := key (of_single (coordFactorIndex l) 1 + of_single (unitFactorIndex (P.shape f).real) (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (indicatorExponent_le _ i _) (indicatorExponent_le _ i _)).trans (by omega))
      (inverseUnitPoly P 𝓛 f l)
    have e1 : evaluationHom2 c x (shiftedCoordPoly P 𝓛 f l) = evaluationHom2 c x (coord2 l) *
        evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [shiftedCoordPoly, map_mul, map_pow]
    have e2 : evaluationHom2 c x (inverseUnitPoly P 𝓛 f l) =
        evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [inverseUnitPoly, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at k1_2
    rw [e2] at k2
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator, stage_factor_unit_eq,
      stage_factor_coord_eq, pow_one] at k1_2 k2
    have hu := (isUnit_eval_stage_factor P 𝓛 g c x E hE (unitFactorIndex (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [stage_factor_unit_eq] at hu
    have hDecomp7 : evaluationHom2 c x (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      evaluationHom2 c x (scaledPoly P 𝓛 g (of_single (unitFactorIndex (P.shape f).real) ((P.shape f).e l).toNat)
        (shiftedCoordPoly P 𝓛 f l)) := rfl
    have intervalProjection2 : evaluationHom2 c x (entryNumeratorPoly P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      evaluationHom2 c x (scaledPoly P 𝓛 g (of_single (coordFactorIndex l) 1 +
        of_single (unitFactorIndex (P.shape f).real) (-(P.shape f).e l).toNat) (inverseUnitPoly P 𝓛 f l)) := rfl
    dsimp only [clearedRepresentatives]
    rw [hDecomp7, intervalProjection2]
    refine ⟨by rw [← k1_2]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, k1_2, k2]
  · have hLower8 := key 0 (fun i => Nat.zero_le _) (leadingCoordPowerPoly P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hLower8
    have hIdentity5 : evaluationHom2 c x (betaNumeratorPoly P 𝓛 D W T e t g none f) =
      evaluationHom2 c x (scaledPoly P 𝓛 g 0 (leadingCoordPowerPoly P 𝓛 e t f)) := rfl
    dsimp only [clearedRepresentatives]
    rw [hIdentity5, hLower8, leadingCoordPowerPoly, map_pow]
