/- Reading edition
Combines invariance under coordinate changes with normalization above two points to extend
a bound B for normalized maps to B + 2 for all maps.
-/

module
public import P.Arithmetic.E.ExplicitBoundReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open ArithmeticCore.UniformDegreeBound2

namespace NormalizedPointBoundTransfer

variable {F : Type} [Field F] {δ : ℕ}

theorem preperiodicCountAtMost_mono {f : HomogeneousMap2 F δ} {B C : ℕ} (h : f.preperiodicCountAtMost B) (hBC :
    B ≤ C) : f.preperiodicCountAtMost C :=
  le_trans h (by exact_mod_cast hBC)

end NormalizedPointBoundTransfer

open NormalizedPointBoundTransfer in
theorem point_bound_of_normalized_bound : NormalizedPointBoundTransfer := by
  intro hGaloisCompat hMin F _ _ B hB δ hδ f
  by_cases h2 : f.preperiodicCountAtMost 2
  · exact preperiodicCountAtMost_mono h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact preperiodicCountAtMost_mono ((hGaloisCompat F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
