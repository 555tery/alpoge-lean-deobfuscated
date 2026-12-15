/- Reading edition
Combines valuation criteria, number field height estimates and coefficient bounds after
substitution to establish the first effective condition for forms of degree at least
three.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces2

theorem first_effective_condition_of_bounds : SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → IntegralCoefficientBound → SIntegralFormHeightBound := by
  intro sixteenSymplecticForm interleave sh domainMulAction n d r d3
  obtain ⟨c, hc⟩ := domainMulAction n d r d3
  refine ⟨r * c, fun K _ _ rk S F hF hSAux => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hProdPos := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc K rk _ (map (algebraMap _ K) F) hProdPos (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (interleave.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (interleave.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((sixteenSymplecticForm n _ F).2.2.2.2.2.1 O _).2.2.2.2 hSAux⟩
  have hOneLeProd : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 hProdPos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLePow := one_le_pow₀ (n := c) (one_le_mul_of_one_le_of_one_le hOneLeProd D1)
  have c1 : (0 : ℝ) < c + 1 := by positivity
  refine ⟨g, fun α => ((sh K _).2.1 ((c + 1) * _) (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left c.cast_nonneg) hOneLePow) ⟨(hg α).1, fun ι => ((hg α).2 ι).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hOneLePow))⟩).trans ?_⟩
  rw [rk, mul_assoc, Real.log_mul c1.ne' (one_pos.trans_le hOneLePow).ne', Real.log_pow, Real.log_mul (one_pos.trans_le hOneLeProd).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos c1]) r.cast_nonneg

end SmoothHypersurfaces2
