/- Reading edition
Shows that ring homomorphisms send ideal combinations into the span of the images and that
invertible factorials make smaller positive integers units.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

private theorem bounded_mono175 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem map_mem_span_range_comp {R S κ : Type} [CommRing R] [CommRing S] (F : R →+* S) (f : κ → R) {p : R}
    (hp : p ∈ Ideal.span (Set.range f)) : F p ∈ Ideal.span (Set.range (F ∘ f)) := by
  have := Ideal.mem_map_of_mem F hp
  rwa [Ideal.map_span, ← Set.range_comp] at this

theorem is_unit_nat_cast_of_factorial {Λ : Type} [CommRing Λ] {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hM : IsUnit ((M ! : ℕ) : Λ)) : IsUnit (N : Λ) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hN hNM)) hM

theorem regularity_of_lift : RegularityOfLift := by
  intro G G' hL hSM hS g σ κ _ _ f h hcard hf hh hreg Λ _ hunit x hx
  have hG := hL.1
  have h1 : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  have h2 : G (g + 2) ≤ G^[2] g := hG.growth_le_step h1
  have h3 : G (G (g + 2)) ≤ G^[3] g := hG.growth_le_step h2
  have hg2 : g + 2 ≤ G (g + 2) := hG.add_two_le_growth (g + 2) |>.trans' (by omega)
  have hB' : G (g + 2) ≤ G' g := hL.le h2 (by norm_num)
  have hN' : G (G (g + 2)) ≤ G' g := hL.le h3 (by norm_num)
  obtain ⟨m, B, hBs, hAB, hBEstimate⟩ := hSM (g + 2) σ Unit Unit κ (Matrix.of fun _ _ => h) f
    ⟨by simp only [card_unit]; omega, fun _ _ => bounded_mono175 (by omega) hh⟩ (by omega)
    (fun j => bounded_mono175 (by omega) (hf j))
  have hFactUnit : IsUnit (((G (g + 2))! : ℕ) : Λ) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hB')) hunit
  obtain ⟨z, hz⟩ := hBEstimate Λ hFactUnit (fun _ => x) (fun _ => by
    simpa [Matrix.mulVec, dotProduct] using hx)
  have hgen : ∀ j, castPoly2 Λ (B () j) ∈ castIdeal Λ f := by
    intro j
    have hj : h * B () j ∈ Ideal.span (Set.range f) := by
      simpa [Matrix.mul_apply] using hAB () j
    have hQ : castPoly2 ℚ (B () j) ∈ castIdeal ℚ f := by
      apply hreg
      have := map_mem_span_range_comp (castPoly2 ℚ) f hj
      rw [map_mul] at this
      exact this
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hQ
    obtain ⟨N, y, hNBound, hNLeMul, -, hy⟩ := hS (G (g + 2)) σ Unit κ (Matrix.of fun _ k => f k) (fun _ => B () j)
      ⟨by simp only [card_unit]; omega, fun _ k => bounded_mono175 (by omega) (hf k)⟩
      (fun _ => hBs.2 () j)
      ⟨c, by funext u; simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]⟩
    have hMulMem6 : (N : MvPolynomial σ Λ) * castPoly2 Λ (B () j) ∈ castIdeal Λ f := by
      have e := congrArg (castPoly2 Λ) (congrFun hy ())
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, map_sum, map_mul, map_natCast,
        nsmul_eq_mul] at e
      rw [← e]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have hNSpec2 : IsUnit (N : MvPolynomial σ Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial σ Λ)]
      exact (is_unit_nat_cast_of_factorial hNBound (hNLeMul.trans hN') hunit).map C
    exact (Ideal.unit_mul_mem_iff_mem _ hNSpec2).1 hMulMem6
  have hxz := congrFun hz ()
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxz
  rw [← hxz]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgen j)

end ArithmeticCore.Specialization12
