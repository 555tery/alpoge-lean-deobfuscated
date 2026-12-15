/- Reading edition
Characterizes algebraicity over an intermediate field by vanishing of derivations and
supplies a coordinate expansion for derivations in characteristic zero.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.D.DerivationsAndTranscendenceBases

theorem SmoothHypersurfaces2.algebraicity_and_derivation_expansion : SmoothHypersurfaces2.DerivationCriteria := fun _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨fun a D h => SmoothHypersurfaces2.hFamily7.derivation_eq_zero_of_is_algebraic_adjoin D h a, SmoothHypersurfaces2.hFamily7.is_algebraic_adjoin_of_derivations_eq_zero⟩, fun _ _ => SmoothHypersurfaces2.hFamily7.exists_dual_derivations2, fun _ _ _ _ _ => ⟨SmoothHypersurfaces2.hFamily7.up, fun _ _ _ => SmoothHypersurfaces2.hFamily7.derivation_eq_sum_transcendence_basis⟩⟩
