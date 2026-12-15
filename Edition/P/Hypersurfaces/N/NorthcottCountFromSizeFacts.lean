/- Reading edition
Derives an explicit Northcott property, namely that elements of a number field with
logarithmic height at most B form a finite set of size at most exp(16·[K:ℚ]²·B).
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.N.NorthcottCounting

set_option autoImplicit false
namespace SmoothHypersurfaces2.Vojta

theorem northcott_card_le_exp : SizeHeightComparison → BoundedHeightCounting := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := NorthcottCounting.exists_nat_between_exp_bounds hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := NorthcottCounting.exists_finset_cover_of_bounded_conjugates K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, prodB, b1, b2⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, prodB, b1.trans e, b2⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end SmoothHypersurfaces2.Vojta
