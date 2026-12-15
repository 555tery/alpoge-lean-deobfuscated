/- Reading edition
Combines nonexpansiveness of place centers with Busemann estimates to bound the prime sum
of valuation pairings and its variation under multiplication by powers.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem busemann_zero_left (n : v.T.toMeasuredLattice.X) : v.b 0 n = 0 := by
  simpa using v.busemann_smul_shift 0 0 0 n

theorem center_dist_le (y y' : Filtration2 𝔏) : dist (v.nu2 y) (v.nu2 y') ≤ dist y y' :=
  (v.center_properties y y').1.trans (Filtration2.dist_truncation_le v.mass_eq_one y y')

theorem busemann_center_sub_le (y y' z z' : Filtration2 𝔏) :
    v.b y (v.nu2 z) - v.b y' (v.nu2 z') ≤ dist y y' * norm2 z + norm2 y' * dist z z' := by
  have volume3 : ∀ w, v.volume3 (v.nu2 w) = 0 := fun w => (v.center_properties w w).2.1
  have h₁ := (v.center_properties y y').2.2.2.2 (v.nu2 z) ImportedChain.o (volume3 z) v.height_origin
  have h₂ := (v.center_properties y' 0).2.2.2.2 (v.nu2 z) (v.nu2 z') (volume3 z) (volume3 z')
  rw [v.busemann_origin, v.busemann_origin, v.dist_center_origin] at h₁
  rw [v.busemann_zero_left, v.busemann_zero_left] at h₂
  have e₁ : dist y.center2 y'.center2 * norm2 z.center2 ≤ dist y y' * norm2 z :=
    mul_le_mul (Filtration2.dist_truncation_le v.mass_eq_one y y') (Filtration2.norm_truncation_le v.mass_eq_one z)
        (normOf_nonneg _) dist_nonneg
  have e₂ : dist y'.center2 (0 : Filtration2 𝔏).center2 * dist (v.nu2 z) (v.nu2 z') ≤ norm2 y' * dist z z' :=
    mul_le_mul (Filtration2.dist_truncation_le v.mass_eq_one y' 0) (v.center_dist_le z z') dist_nonneg (normOf_nonneg _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end IndexSet

namespace ArithmeticModel
variable {A : ArithmeticModel}

theorem local_pairing_zero_of_valuation_zero {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.localValuationPairing ℓ u y z = 0 := by
  rw [localValuationPairing, h, Nat.cast_zero, ((A.pl ℓ).center_properties z z).2.2.2.1, IndexSet.busemann_origin, mul_zero]

theorem has_sum_local_valuation_pairing (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.localValuationPairing ℓ u y z)
    (A.auxiliary_structure_of_components u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.localValuationPairing ℓ 0 y z = 0 := fun ℓ => local_pairing_zero_of_valuation_zero (padicValInt.zero) y z
    simpa only [auxiliary_structure_of_components, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [valuationPairing_eq_finite_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    local_pairing_zero_of_valuation_zero (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem valuation_pairing_sub_le (u : ℤ) (y y' z z' : A.M.F) :
    A.auxiliary_structure_of_components u y z - A.auxiliary_structure_of_components u y' z' ≤ Real.log |(u :
        ℝ)| * (dist y y' * norm2 z + norm2 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_local_valuation_pairing u y z).sub (has_sum_local_valuation_pairing u y' z'))
    ((hasSum_log_mul_padicValInt u).mul_right _)
  have h := (A.pl ℓ).busemann_center_sub_le y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [normOf_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast] at h
  rw [localValuationPairing, localValuationPairing, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem valuation_pairing_zero_left (u : ℤ) (z : A.M.F) : A.auxiliary_structure_of_components u 0 z = 0 := by
  simp only [auxiliary_structure_of_components, localValuationPairing, IndexSet.busemann_zero_left, mul_zero, finsum_zero]

theorem abs_valuation_pairing_le (u : ℤ) (y z : A.M.F) : |A.auxiliary_structure_of_components u y z| ≤ Real.log |(u :
    ℝ)| * (norm2 y * norm2 z) := by
  have h₁ := valuation_pairing_sub_le u y 0 z z
  have h₂ := valuation_pairing_sub_le u 0 y z z
  rw [valuation_pairing_zero_left, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [norm2]; linarith, by rw [norm2]; linarith⟩

theorem valuation_pairing_mul_pow_diff_le {v' u : ℤ} (hWitness : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.auxiliary_structure_of_components (v' * u ^ r) y z - A.auxiliary_structure_of_components u y w| ≤
      Real.log |(v' : ℝ)| * (norm2 y * norm2 z) + Real.log |(u : ℝ)| * (norm2 y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.localValuationPairing ℓ (v' * u ^ r) y z - A.localValuationPairing ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (norm2 y * norm2 z) +
        Real.log ℓ * padicValInt ℓ u * (norm2 y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hWitness (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [localValuationPairing, localValuationPairing, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have hSmulDistLe : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * norm2 z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [MetricCone.dist_smul_smul, ← mul_smul, dist_scale, dist_comm _ w, norm2]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).busemann_center_sub_le y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).busemann_center_sub_le y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hSmulDistLe (normOf_nonneg y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (has_sum_local_valuation_pairing (v' * u ^ r) y z).sub (has_sum_local_valuation_pairing u y w)
  have bound := ((hasSum_log_mul_padicValInt v').mul_right (norm2 y * norm2 z)).add
    ((hasSum_log_mul_padicValInt u).mul_right (norm2 y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end ArithmeticModel

end AuxiliaryTheory
