/- Reading edition
Bounds scaled coordinate weights by p^(n−1) times the index weight bound, shows the graded
projection lies in the exact-weight submodule, and assembles the selected endpoint
implication.
-/

import P.NumberFields.H.HomogenizedWittEvaluationLaws

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 pairGradingTwist ackermannBound2 extendedWeight
    extendedWeightNat HeightNormalization LocalModels scaledSubstitution scaledWeightExact
    special_sets_and_minimal_closure)

namespace HomogenizationSubstitutionImplication

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem scaled_coord_weight_le_pow_mul_bound (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : WittMultiIndex (fun _ : ExtendedIndex2 ι Unit s => n))
    (h : indexWeight p (extendedWeight n k τ) a ≤ E) : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight
        p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ExtendedIndex2 ι Unit s, extendedWeight n k τ t = (extendedWeightNat n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [extendedWeight, extendedWeightNat]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a : ℝ) =
      (p : ℝ) ^ m * indexWeight p (extendedWeight (m + 1) k τ) a := by
    simp only [ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight, indexWeight, Finsupp.weight_apply,
        Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, coordWeight]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p (m + 1) k τ a ≤ p ^ m * E)

theorem graded_mem_of_support_weight_le (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι Unit s => n))
    (hF : ∀ a ∈ F.support, ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a ≤ N) :
    LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ N F ∈ scaledWeightExact p
        (PrimeCoordinates.PrimeFieldClosure p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ _ = N
  have h1 : ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ (Finsupp.single
      (special_sets_and_minimal_closure (ι := ι) (φ := Unit) (s :=
      s) n hn) (N - ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a)) =
      N - ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a := by
    show Finsupp.weight (fun v : CoordIndex (fun _ : ExtendedIndex2 ι Unit s => n) => extendedWeightNat n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ (a + _) =
      ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ a +
      ArithmeticCore.E.PositivelyHomogeneous.scaledCoordWeight p n k τ _ from map_add _ _ _, h1]
  omega

end HomogenizationSubstitutionImplication

open HomogenizationSubstitutionImplication in
theorem selectedEndpoint : HomogenizationSubstitutionImplication := by
  intro _ _ hScale hESpec hCoeffVanish ι s n k hn τ p _ E P hP m z' hMulEqOne hOtherZSpec
  set c : PrimeCoordinates.PrimeFieldClosure p := (z' pairGradingTwist).coeff 0 with hcEq
  have hCoeffZeroMulC : m.coeff 0 * c = 1 := by
    rw [hcEq, ← WittVector.mul_coeff_zero, hMulEqOne, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hCoeffZeroMulC
    exact zero_ne_one hCoeffZeroMulC
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ExtendedIndex2 ι Unit s → ResidueClosureWittVectors p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ extendedWeightNat n k τ l) * z' l with hx
  have hxt : (x pairGradingTwist).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show extendedWeightNat n k τ (pairGradingTwist : ExtendedIndex2 ι Unit s) = 1 from rfl, pow_one, ← hcEq, inv_mul_cancel₀ hc]
  have hW := graded_mem_of_support_weight_le (k := k) hn τ (p ^ (n - 1) * E)
    (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)
    fun a ha => scaled_coord_weight_le_pow_mul_bound hn τ E a (((Finsupp.mem_supported
        (PrimeCoordinates.PrimeFieldClosure p) _).mp hP) ha)
  have h1 := hScale ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (PrimeCoordinates.PrimeFieldClosure p) _ z' (LocalModels p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ
      (p ^ (n - 1) * E)
      (scaledSubstitution (s := s) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P)) = 0 := hOtherZSpec
  rw [h0, mul_zero] at h1
  have h2 : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledSubstitution (s := s) (φ :=
      Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← hESpec ι s n k hn τ p E _ x hxt]
    exact h1
  have hTeichMulInverse : (WittVector.teichmuller p c * m) * x pairGradingTwist = 1 := by
    simp only [hx]
    rw [show extendedWeightNat n k τ (pairGradingTwist : ExtendedIndex2 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' pairGradingTwist) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' pairGradingTwist) by ring, hcc, hMulEqOne, one_mul]
  rw [hCoeffVanish ι s n k τ p P x _ hn hxt hTeichMulInverse] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (PrimeCoordinates.PrimeFieldClosure p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show extendedWeightNat n k τ (Sum.inl l : ExtendedIndex2 ι Unit s) = ackermannBound2 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ ackermannBound2 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ ackermannBound2 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ ackermannBound2 n k τ l *
        (m ^ ackermannBound2 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end ArithmeticCore.NumberFields.PositivelyHomogeneous
