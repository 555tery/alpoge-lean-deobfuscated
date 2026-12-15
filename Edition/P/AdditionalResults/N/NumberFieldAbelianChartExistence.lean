/- Reading edition
Uses arithmetic data supplied by the integral and Thue corollaries to establish finite
chart presentations for abelian varieties over number fields.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements
import P.AdditionalResults.A.AbelianPeriodModelArithmeticTransfer
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace AbelianSetting2

open NumberField

theorem abelian_charts_exist : AbelianChartsExist := by
  intro K _ A
  obtain ⟨cmFieldPropertiesProof, lists⟩ := mainStatement_holds2
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, coneVariety⟩ := cmFieldPropertiesProof.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (coneVariety A).2.2.1.toFinset
  have good : A.HasGoodReductionAwayFrom A.dimension7 δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, trivialPeriodEncoding⟩ :=
    (((lists _ _).1 ArithmeticCore.EffectiveDiophantineBounds2.vojta_elimination_height_bound).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := trivialPeriodEncoding
  exact ⟨_, ⟨c⟩⟩

end AbelianSetting2
