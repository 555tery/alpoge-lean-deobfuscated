/- Reading edition
Computes the sum of logarithmic place bounds for a positive integer N as twice the number
field degree times log N.
-/

module
public import P.Arithmetic.L.LogarithmicPlaceProductFormula

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ProductFormulaProperties
open NumberField Module ArithmeticCore.Complete2

variable {F : Type} [Field F] [NumberField F]

private lemma norm_pnat_cast_pos (w : IndexSet F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma log_bound_eq_abs_log_norm (w : IndexSet F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := norm_pnat_cast_pos w N
  rw [IndexSet.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma log_norm_pnat_infinite_place (v : InfinitePlace F) (N : ℕ+) :
    Real.log (IndexSet.norm (Sum.inl v : IndexSet F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [IndexSet.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma norm_pnat_finite_place_le_one (v : FinitePlace F) (N : ℕ+) : IndexSet.norm (Sum.inr v : IndexSet F) ((N : ℕ) : F) ≤ 1 := by
  simp only [IndexSet.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma sum_infinite_log_norm_pnat (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (IndexSet.norm (Sum.inl v : IndexSet F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [log_norm_pnat_infinite_place]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finsum_log_bound (N : ℕ+) :
    ∑ᶠ w : IndexSet F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | IndexSet.norm (Sum.inr v : IndexSet F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (finite_places_norm_ne_one hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (IndexSet.norm (Sum.inr v : IndexSet F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v hWitness h => hWitness (by beta_reduce; rw [h, Real.log_one])
  have hSuppFinite : (fun v : FinitePlace F => Real.log (IndexSet.bound (Sum.inr v : IndexSet F) N)).support.Finite :=
    hfin.subset fun v hWitness h => hWitness (by beta_reduce; rw [log_bound_eq_abs_log_norm, h, Real.log_one, abs_zero])
  have hxApplied := finsum_log_norm_eq_zero hx
  rw [finsum_places_eq_sum_add_finsum _ hsupp, sum_infinite_log_norm_pnat] at hxApplied
  have hinl : ∀ v : InfinitePlace F, Real.log (IndexSet.bound (Sum.inl v : IndexSet F) N) =
      Real.log (IndexSet.norm (Sum.inl v : IndexSet F) ((N : ℕ) : F)) := fun v => by
    rw [log_bound_eq_abs_log_norm, abs_of_nonneg]
    rw [log_norm_pnat_infinite_place]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (IndexSet.bound (Sum.inr v : IndexSet F) N) =
      -Real.log (IndexSet.norm (Sum.inr v : IndexSet F) ((N : ℕ) : F)) := fun v => by
    rw [log_bound_eq_abs_log_norm, abs_of_nonpos (Real.log_nonpos (norm_pnat_cast_pos _ N).le (norm_pnat_finite_place_le_one v N))]
  rw [finsum_places_eq_sum_add_finsum _ hSuppFinite]
  simp only [hinl, hinr, sum_infinite_log_norm_pnat, finsum_neg_distrib]
  linarith
end ArithmeticCore.Complete2.ProductFormulaProperties
