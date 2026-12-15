/- Reading edition
Shows asymptotic restriction is preserved under sums into sigma tensors, that
asymptotically monotone valuations respect it, and conversely derives restriction from
valuation inequalities on identity placements.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionClosureProperties
public import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.A.AsympRestrictionValuationDuality

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O : GrowthClass} [Nonempty V]

theorem AsympRestricts.sum_le_sigma {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, AsympRestricts O (S i) (T i)) : AsympRestricts O (∑ i, S i) (sigmaTensor T) :=
  OrderDual.sum_asymp_restricts_sigma_tensor hT h

theorem TensorValuation.AsympMonotone.le' {P : Type} {F : TensorValuation P} (hF : F.AsympMonotone O) {S : (∀ v,
    X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : AsympRestricts O S T) (y : V → P) : F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.nonneg2 _
  obtain ⟨q, hq, hS⟩ := exists_integral_scaling S
  have hq' : (q : ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.smul_left2 q) hS (smul_ne_zero hq' hS0) y

theorem AsympRestricts.eventually_restricts_tensorPow {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.AsympMonotone O → F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) : AsympRestricts O S T := by
  inhabit V
  exact OrderDual.asympRestricts_of_forall_val_le hT h0 h

end AuxiliaryTheory
