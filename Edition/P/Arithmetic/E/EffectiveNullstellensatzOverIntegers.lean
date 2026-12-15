/- Reading edition
Shows that integer polynomials without a common complex zero generate the unit ideal over
the rationals, and lifts this to an integer factorial membership statement under growth
hypotheses.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

theorem one_mem_span_rat_of_no_common_zero {σ κ : Type} [Fintype σ] (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) : (1 : MvPolynomial σ ℚ) ∈ castIdeal ℚ f := by
  have hz : zeroLocus ℂ (castIdeal ℚ f) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := hf x
    apply hj
    have := hx (castPoly2 ℚ (f j)) (Ideal.subset_span ⟨j, rfl⟩)
    rwa [castPoly2, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have h1 : (1 : MvPolynomial σ ℚ) ∈ (castIdeal ℚ f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
    simp
  rw [Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)]
  exact Submodule.mem_top

theorem effective_nullstellensatz_of_lift : NullstellensatzFromSolution := by
  intro G G' hL hS g σ κ _ _ f hcard hb hf
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp (one_mem_span_rat_of_no_common_zero f hf)
  let A : Matrix (Fin 1) κ (MvPolynomial σ ℤ) := Matrix.of fun _ j => f j
  let b : Fin 1 → MvPolynomial σ ℤ := fun _ => 1
  have hUpper : Small2 (g + 1) A := ⟨by simp; omega, fun _ j => (polynomial_bound_properties2 σ σ g (g + 1) (f j) 0).1 (Nat.le_succ g) (hb j)⟩
  have hSolution : ∃ x, A.map (castPoly2 ℚ) *ᵥ x = castPoly2 ℚ ∘ b := by
    refine ⟨c, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, b, Function.comp_apply, map_one]
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, x, hN, hNG, -, hx⟩ := hS (g + 1) σ (Fin 1) κ A b hUpper (fun _ => by simpa using (polynomial_bound_properties2 σ σ (g + 1) (g + 1) 0 0).2.2.2.1 1 Nat.one_le_two_pow) hSolution
  have hmem : ((N : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f) := by
    have h0 := congrFun hx 0
    simp only [mulVec, dotProduct, Matrix.of_apply, A, b, Pi.smul_apply, nsmul_eq_mul, mul_one] at h0
    rw [← h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : N ≤ G' g := by
    refine hL.le (i := 2) ?_ (by norm_num)
    exact hNG.trans (hL.1.growth_le_step (i := 1) (hL.1.add_le_iterate 1 g))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hle
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hmem

end ArithmeticCore.Specialization12
