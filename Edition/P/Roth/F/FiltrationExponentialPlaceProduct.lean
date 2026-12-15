/- Reading edition
Expresses the exponential of a filtration quantity as a product of archimedean exponential
factors and inverse powers of finite place norms.
-/

module
public import P.Roth.S.SubspaceMinimaAndWedgeRigidity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2.FiltrationGeometry2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem residueFieldSize_pos (v : FinitePlace K) : 0 < placeNorm2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold placeNorm2
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem exp_localWeightBalance_ofSelectedForms {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
    (finiteIndex3 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (placeWeightSum (LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, placeNorm2 v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (residueFieldSize_pos v), zpow_neg, zpow_natCast]

end ArithmeticCore.Roth2.Subspace2.FiltrationGeometry2
