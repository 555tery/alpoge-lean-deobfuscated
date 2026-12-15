/- Reading edition
Derives the second companion statement for smooth hypersurfaces by applying the Szpiro
hypothesis with the degree of the given number field.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.F.FinitenessOfBoundedHomogeneousForms

theorem SmoothHypersurfaces2.second_companion_of_szpiro : SmoothHypersurfaces2.Szpiro2 → SmoothHypersurfaces2.EquivalentFormFiniteness := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(SmoothHypersurfaces2.BoundedHomogeneousForms.fin (SmoothHypersurfaces2.BoundedHomogeneousForms.finite_log_height_le _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨SmoothHypersurfaces2.BoundedHomogeneousForms.hom f a g.val, u⟩⟩
