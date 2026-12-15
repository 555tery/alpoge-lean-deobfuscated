/- Reading edition
Shows that truncation removes the degree component of a filtration, decomposes squared
distances accordingly, and derives contraction and midpoint inequalities.
-/

module

public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone CompleteCATZeroSpace
variable {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1)
include hm

theorem degree_truncation (x : Filtration2 L) : x.center2.mean2 = 0 := by rw [center2, degree_translate, hm]; ring

theorem truncation_translate (x : Filtration2 L) (c : ℝ) : (x.translate2 c).center2 = x.center2 := by
  rw [center2, center2, translate_translate, degree_translate, hm]; congr 1; ring

theorem truncation_idempotent (x : Filtration2 L) : x.center2.center2 = x.center2 := truncation_translate hm x _

theorem truncation_const (c : ℝ) : (const c : Filtration2 L).center2 = 0 := by
  rw [← zero_translate, truncation_translate hm, center2, first_moment_eq_zero2, neg_zero, translate_zero]

theorem inner_truncation (x y : Filtration2 L) : pairing2 x.center2 y.center2 = pairing2 x y - x.mean2 * y.mean2 := by
  rw [show y.center2 = y.translate2 (-y.mean2) from rfl, inner_translate_right, degree_truncation hm, center2, inner_translate_left]; ring

theorem normOf_truncation_sq (x : Filtration2 L) : norm2 x.center2 ^ 2 = norm2 x ^ 2 - x.mean2 ^ 2 := by
  rw [← inner_self, ← inner_self, inner_truncation hm, sq]

theorem dist_sq_eq_truncation_add_degree (x y : Filtration2 L) : dist x y ^ 2 = dist x.center2 y.center2 ^ 2 +
    (x.mean2 - y.mean2) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_truncation_sq hm, normOf_truncation_sq hm,
      inner_truncation hm]; ring

theorem dist_truncation_le (x y : Filtration2 L) : dist x.center2 y.center2 ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_truncation_add_degree hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem normOf_truncation_le_dist_const (x : Filtration2 L) (c : ℝ) : norm2 x.center2 ≤ dist x (const c) := by
  have := dist_truncation_le hm x (const c)
  rwa [truncation_const hm] at this

theorem norm_truncation_le (x : Filtration2 L) : norm2 x.center2 ≤ norm2 x := normOf_truncation_le_dist_const hm x 0

theorem dist_const_sq (x : Filtration2 L) (c : ℝ) : dist x (const c) ^ 2 = norm2 x.center2 ^ 2 + (x.mean2 - c) ^ 2 := by
  rw [dist_sq_eq_truncation_add_degree hm, truncation_const hm, firstMoment_const, hm, mul_one, norm2]

theorem normOf_truncation_mid_sq_le (x y : Filtration2 L) :
    norm2 (mid x y).center2 ^ 2 ≤ (norm2 x.center2 ^ 2 + norm2 y.center2 ^ 2) / 2 - dist x.center2 y.center2 ^ 2 / 4 := by
  have cn := dist_sq_interp_le x y (const ((x.mean2 + y.mean2) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_sq hm, dist_const_sq hm, dist_const_sq hm,
    dist_sq_eq_truncation_add_degree hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((interp x y (1 / 2)).mean2 - (x.mean2 + y.mean2) / 2)]

end Filtration2
end AuxiliaryTheory
