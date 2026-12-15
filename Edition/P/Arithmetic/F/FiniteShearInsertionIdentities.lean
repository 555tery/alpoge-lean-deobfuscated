/- Reading edition
Shows that simultaneous shears preserve bottom rows and that adding one coefficient to the
support amounts to a single row operation.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem map_shear_eq_self_of_coeff_zero (top bot : B → σ) (c : B → ℤ) (Z : σ → IntegerObservable) (hc : ∀ β, c β = 0) :
    map_mem2 (coordinateShear2 top bot c) Z = Z := by
  funext α ω
  simp [map_mem2, coordinateShear2, hc]

theorem transvection_one_zero2 (Z : σ → IntegerObservable) (α γ : σ) : transvectionElem Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [transvectionElem]
  · simp [transvectionElem, Function.update_apply, h]

theorem map_shear_bot (top bot : B → σ) (hs : SeparatedByPoints top bot) (c : B → ℤ) (Z : σ → IntegerObservable) (β : B) :
    map_mem2 (coordinateShear2 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [map_mem2, coordinateShear2]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem map_shear_insert_eq_row_comb [DecidableEq B] (top bot : B → σ) (hs : SeparatedByPoints top bot) (c : B → ℤ) (Z : σ → IntegerObservable) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    map_mem2 (coordinateShear2 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      transvectionElem (map_mem2 (coordinateShear2 top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [transvectionElem, Function.update_self]
    rw [map_shear_bot top bot hs]
    simp only [map_mem2, coordinateShear2]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [transvectionElem, Function.update_of_ne hα]
    simp only [map_mem2, coordinateShear2]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have hBetaNeB : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, hBetaNeB]
    · simp [hβ]

theorem coeff_restrict_univ [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end ArithmeticCore.E.InfiniteDepthScaling
