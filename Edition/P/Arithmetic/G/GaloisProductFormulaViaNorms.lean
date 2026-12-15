/- Reading edition
Expresses sums of normalized orders and logarithmic absolute values over Galois conjugates
through the rational norm to derive the averaged product formula.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.N.NormalizedValuationArithmetic
public import P.Arithmetic.P.PadicLogarithmSums

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem normalized_ord_prod {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : normalizedValue2 w q (∏ i ∈ s, f i) = ∑ i ∈ s, normalizedValue2 w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (Approximation3.normalized_order_laws L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (Approximation3.normalized_order_laws L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable [IsGalois ℚ L]

theorem sum_normalized_ord_eq_padic_val_rat_norm {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, normalizedValue2 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← normalized_ord_prod hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (Approximation3.normalized_order_laws L w q hw).1 _ hN]
  simp

theorem sum_log_norm_conjugates_eq_log_abs_norm (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

theorem product_formula2 : GaloisAverageProductFormula := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (normalizedValue2 (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [sum_normalized_ord_eq_padic_val_rat_norm (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, sum_log_norm_conjugates_eq_log_abs_norm τ hy]
  have hsum := (HasSmallRelation3.PadicLogSum.hasSum_padicValRat_log hN).tsum_eq
  rw [tsum_eq_finsum (HasSmallRelation3.PadicLogSum.finite_padicValRat_ne_zero hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold galoisLocalAverage
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

end ArithmeticCore.UniformSelection.PolyNorms
