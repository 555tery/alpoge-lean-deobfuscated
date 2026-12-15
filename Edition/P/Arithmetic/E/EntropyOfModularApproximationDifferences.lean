/- Reading edition
Bounds the entropy of each coordinate difference between two modular approximations by
binary entropy plus a logarithmic term when their errors sum to at most one half.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLaws
import P.PrimeCoordinates.L.LocalEntropyInequalities

open MeasureTheory
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E

theorem modular_coupling_diff_entropy_le : modApproxDifferenceEntropyBound := by
  intro σ _ _ q _ Z E E' p p' hE hEquiv hpp α
  have h1 : PrimeCoordinates.Loc (E α) := PrimeCoordinates.Loc.comp hE.1.1 (fun v => v α)
  have h2 : PrimeCoordinates.Loc (E' α) := PrimeCoordinates.Loc.comp hEquiv.1.1 (fun v => v α)
  have hloc : PrimeCoordinates.Loc (fun ω => E α ω - E' α ω) := (h1.pair2 h2).comp (fun x => x.1 - x.2)
  have hLocAtZero := PrimeCoordinates.entropy_le_fano_const hloc 0
  rw [ZMod.card] at hLocAtZero
  set r := PrimeCoordinates.prob (fun ω => E α ω - E' α ω ≠ 0) with hrDef
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ PrimeCoordinates.pairConsistencyIndicator.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β,
        E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ PrimeCoordinates.prob (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          PrimeCoordinates.prob (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEquiv.2
  have hBinEntropyLe : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have hLogQNonneg : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr hLogQNonneg
  linarith

end ArithmeticCore.E.CoordIndex
