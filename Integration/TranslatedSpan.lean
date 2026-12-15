import RationalAbc.LocalEstimate.TranslatedSpan
import P.M57609

/-!
# The translated span at the original type

The two duality records have the same five laws. Transfer the hypotheses
field by field, keeping the original maps π and E.
-/

namespace RationalAbcReading.Original

open w439130.w873140

-- Project 11 · P.M30284 · lines 33–63 · adapted
theorem pointInTranslatedSpan : w823176 := by
  intro p _ ι _ _ dep π E h
  exact LocalEstimate.point_in_translated_span p ι dep π E
    ⟨h.surj, h.ker, h.w265309, h.w905348, h.w278090⟩

end RationalAbcReading.Original
