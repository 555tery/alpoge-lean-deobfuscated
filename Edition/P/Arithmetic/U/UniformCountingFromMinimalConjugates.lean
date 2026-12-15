/- Reading edition
Combines conjugation invariance with existence of minimal conjugates to extend a bound for
minimal maps to all maps by taking its maximum with two.
-/

module
public import P.Arithmetic.M.MinimalConjugateExistence

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

namespace MinimalCaseReduction

variable {F : Type} [Field F] {δ : ℕ}

theorem preperiodicCountAtMost_mono {f : HomogeneousMap2 F δ} {B C : ℕ} (h : f.preperiodicCountAtMost B) (hBC :
    B ≤ C) : f.preperiodicCountAtMost C :=
  le_trans h (by exact_mod_cast hBC)

end MinimalCaseReduction

open MinimalCaseReduction in
theorem minimal_case_reduction : MinimalCaseReduction := by
  intro hGaloisCompat hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.preperiodicCountAtMost 2
  · exact preperiodicCountAtMost_mono h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact preperiodicCountAtMost_mono ((hGaloisCompat F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end ArithmeticCore.UniformDegreeBound2
