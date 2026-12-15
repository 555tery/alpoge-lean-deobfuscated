/- Reading edition
Uses the ultrametric bound for dot products to prove nonnegativity of logarithmic norm
ratios and the resulting finite place proximity.
-/

module
public import P.Roth.T.TruncatedCountingFrameInequality

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finiteNorm_nonneg5 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem le_finiteNorm2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem dotProduct_le_finiteNorm_mul {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finiteNorm2 v x * finiteNorm2 v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finiteNorm2 v x * finiteNorm2 v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finiteNorm_nonneg5 v x) (finiteNorm_nonneg5 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (le_finiteNorm2 v x i) (le_finiteNorm2 v y i) (apply_nonneg v _) (finiteNorm_nonneg5 v x)

private theorem log_finiteNorm_mul_div_dotProduct_nonneg {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finiteNorm2 v x * finiteNorm2 v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (dotProduct_le_finiteNorm_mul v y x))

theorem truncated_counting_sum_nonneg : TruncatedCountingSumNonneg := by
  intro K _ _ n q L x
  unfold truncatedCountingSum
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => log_finiteNorm_mul_div_dotProduct_nonneg v (L j) x

end ArithmeticCore.Roth2.Subspace2
