/- Reading edition
Combines local point realization, arithmetic estimates, and a parameterized implication
between bounds to establish the atlas frame transfer statement.
-/

import P.Vojta.E.ExplicitTowerBoundsForCutParametersPart2

namespace ArithmeticCore.V.AtlasAssembly
open AtlasFrameTransferAssembly

theorem assemble_atlas_frame_transfer : AtlasFrameTransferAssembly := by
  intro hPL hHeightSum hSizeAux hLP hAV hSR hCe hSpecH hBC hStageStep3 hEntropyB hGBound2 e err hDF
  exact bound_of_cut_parameters hPL hHeightSum hSizeAux hLP hAV hSR hCe hSpecH hBC hStageStep3 hEntropyB
      (hGBound2 e err hDF) logSizeBudget _ _ fun g j =>
    exists_explicit_cut_parameters ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end ArithmeticCore.V.AtlasAssembly
