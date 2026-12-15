/- Reading edition
Bounds norms and indicator pairings for unit-mass filtrations and expands the Gram pairing
of a discrete bounded filtration as a finite sum.
-/

module

public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone

variable {L : Type*} [CompleteValuedLattice L] {x z : Filtration2 L} {R ϑ : ℝ} {r : ℕ}

theorem zero_bounded2 (hR : 0 ≤ R) : IsBoundedBy (0 : Filtration2 L) R :=
  ⟨Filtration2.step_const_of_le (neg_nonpos.2 hR), fun _ ha => Filtration2.step_const_of_lt (hR.trans_lt ha)⟩

theorem norm_le_of_bounded2 (hL : mass2 L = 1) (hR : 0 ≤ R) (hx : IsBoundedBy x R) : norm2 x ≤ R := by
  have := Filtration2.norm_sq_le_of_step_bounds hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem norm_from_zero_bool_indicator_le_one (hL : mass2 L = 1) (S : L) : norm2 (Filtration2.indicator2 S) ≤ 1 := by
  have := Filtration2.val_le_total S
  rw [hL, ← Filtration2.norm_indicator_sq, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_gram_indicator_le_norm (hL : mass2 L = 1) (S : L) (x : Filtration2 L) : |pairing2 (Filtration2.indicator2 S) x| ≤ norm2 x :=
  (abs_inner_le_norm_mul_norm _ _).trans (mul_le_of_le_one_left (normOf_nonneg x) (norm_from_zero_bool_indicator_le_one hL S))

theorem abs_degree_le (hL : mass2 L = 1) (x : Filtration2 L) : |x.mean2| ≤ norm2 x := by
  simpa [Filtration2.indicator_top, Filtration2.inner_const_left] using abs_gram_indicator_le_norm hL ⊤ x

theorem gram_eq_sum_of_discrete_bounded (hTheta13 : 0 < ϑ) (hz : IsDiscreteBounded z ϑ (r * ϑ)) (u : Filtration2 L) :
    pairing2 z u = -(r * ϑ) * u.mean2 + ϑ * ∑ v : Fin (2 * r), pairing2 (Filtration2.indicator2 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have hSumAdjacentIntegrals := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => Filtration2.intervalIntegrable_inner_indicator z u _ _
  have hStepIntegral : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, pairing2 (Filtration2.indicator2 (z.step a)) u =
      ϑ * pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hTheta13, div_le_iff₀ hTheta13]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [Filtration2.inner_eq_integral_of_step_bounds (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => hStepIntegral k, hSumAdjacentIntegrals]
  congr 2 <;> push_cast <;> ring

theorem discretize_isDiscreteBounded (hTheta13 : 0 < ϑ) (hz : IsBoundedBy z R) (hr : R ≤ r * ϑ) :
    IsDiscreteBounded (z.discretize ϑ 0 hTheta13) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hTheta13.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [Filtration2.step_discretize, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hTheta13] at this
    rw [sub_zero]
    linarith

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
