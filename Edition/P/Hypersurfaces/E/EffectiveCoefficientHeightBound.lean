/- Reading edition
Combines computability, growth bounds, substitution identities and Northcott data to give
a computable G bounding coefficient heights of a suitably reduced GL-translate of an
S-integral form.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces2.Vojta

theorem effective_coefficient_height_bound : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → FormSizeBoundOverBase → SIntegralFormHeightBound := by
  intro _ shiftedVertexProduct hbStep interleave2 sh hMeasA2
  obtain ⟨c, cc, hc⟩ := hMeasA2
  refine ⟨fun σ => c σ + 1, Computable.succ.comp cc, fun n d d3 K _ _ S F hF scaleChain => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hProdPos := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) d3 K _ (map (algebraMap _ K) F) hProdPos
    (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (interleave2.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (interleave2.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((hbStep n _ F).2.2.2.2.2.1 O _).2.2.2.2 scaleChain⟩
  have hOneLeProd : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 hProdPos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hMulBound6 := one_le_mul_of_one_le_of_one_le hOneLeProd D1
  have b := shiftedVertexProduct (c (n + d)) 0 (finrank ℚ K) 0 0 _ 0 finrank_pos hMulBound6
  refine ⟨g, fun α => ((sh K _).2.1 _ (hMulBound6.trans b.1) (hg α)).trans (b.2.2.2.2.2.2.2.2.trans_eq ?_)⟩
  rw [Real.log_mul (one_pos.trans_le hOneLeProd).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m), SmoothHypersurfaces2.Vojta.cond2, add_assoc]

end SmoothHypersurfaces2.Vojta
