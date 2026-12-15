/- Reading edition
Combines the fourth moment energy bound, the sphere energy lower bound, and moment
interpolation to bound p-th moments of sphere exponential sums for p ≥ 4.
-/

module
public import P.Arithmetic.S.SphereExponentialSumMoments

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.LevelBounds
open UnitAddTorus MeasureTheory ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace HigherMomentBound

theorem weight_norm_const_one_eq_card (d n : ℕ) : sphereL2NormSq d n (fun _ => 1) = (spherePoints d n).card := by
  simp [sphereL2NormSq]

theorem sphere_card_sq_le {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : sphereEnergyBound K)
    (hS : SphereEnergyLowerBound) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((spherePoints 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [weight_norm_const_one_eq_card] at h2
  set N : ℝ := ((spherePoints 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * sphereAdditiveEnergy 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem fourth_moment_le_energy_bound {K : ℝ → ℝ} (hE : sphereEnergyBound K) (h4 : FourthMomentEnergyBound) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖sphereFourierSum 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2 := by
  have h : (fun t => ‖sphereFourierSum 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖sphereFourierSum 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖sphereFourierSum 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem sphere_card_mul_l2_norm_sq_rpow_le {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : sphereEnergyBound K)
    (hS : SphereEnergyLowerBound) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((spherePoints 4 n).card : ℝ) * sphereL2NormSq 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        sphereL2NormSq 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (spherePoints 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ sphereL2NormSq 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((spherePoints 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((spherePoints 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((spherePoints 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (sphere_card_sq_le hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end HigherMomentBound

open HigherMomentBound in
theorem higher_moment_bound_holds (h4 : FourthMomentEnergyBound) (hS : SphereEnergyLowerBound) (hP :
    MomentInterpolation) : HigherMomentBound := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (spherePoints 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ sphereL2NormSq 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hKAux11 := hK ε hε
  have hIndexJ : 0 ≤ K ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg hKAux11 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have hNRpowMul : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have hRadRpowMul : sphereL2NormSq 4 n a ^ ((p - 4) / 2) * sphereL2NormSq 4 n a ^ 2 = sphereL2NormSq 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖sphereFourierSum 4 n a t‖ ^ p
      ≤ (((spherePoints 4 n).card : ℝ) * sphereL2NormSq 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖sphereFourierSum 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((spherePoints 4 n).card : ℝ) * sphereL2NormSq 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (fourth_moment_le_energy_bound hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          sphereL2NormSq 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * sphereL2NormSq 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (sphere_card_mul_l2_norm_sq_rpow_le hK hE hS hp hε hn a) hIndexJ
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (sphereL2NormSq 4 n a ^ ((p - 4) / 2) * sphereL2NormSq 4 n a ^ 2) := by ring
    _ = _ := by rw [hNRpowMul, hRadRpowMul]

end ArithmeticCore.IntegralPointCounting2.LevelBounds
