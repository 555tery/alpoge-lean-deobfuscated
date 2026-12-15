/- Reading edition
Constructs an inner product space isomorphic to a space of sections, using a continuous
positive Hermitian pointwise form integrated against a finite open-positive measure, plus
smoothness of operator applications.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace ProjectiveVarieties2.OperatorModel.StandardPencilLemmas

theorem ex {M V : Type} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [AddCommGroup V] [Module ℂ V] (μ : Measure M)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (W : Submodule ℂ (M → V)) (β : M → V → V → ℂ) (ad : ∀ x u u' v, β x (u + u') v = β x u v + β x u' v)
    (hSmulLeft : ∀ x (c : ℂ) u v, β x (c • u) v = starRingEnd ℂ c * β x u v) (hConjSymm2 : ∀ x u v, starRingEnd ℂ (β x v u) = β x u v)
    (hPosDef9 : ∀ x u, u ≠ 0 → 0 < (β x u u).re) (hContinuous15 : ∀ s ∈ W, ∀ s' ∈ W, Continuous fun x => β x (s x) (s' x)) :
    ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (e : S ≃ₗ[ℂ] W), ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, β x ((e s).1 x) ((e s').1 x) ∂μ := by
  have it : ∀ s s' : W, Integrable (fun x => β x (s.1 x) (s'.1 x)) μ := fun s s' =>
    (hContinuous15 _ s.2 _ s'.2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nn : ∀ x u, 0 ≤ (β x u u).re := fun x u => by
    by_cases h : u = 0
    · have := hSmulLeft x 0 u u
      rw [zero_smul, map_zero, zero_mul, ← h] at this
      rw [this, Complex.zero_re]
    · exact (hPosDef9 x u h).le
  let c : InnerProductSpace.Core ℂ W :=
    { inner := fun s s' => ∫ x, β x (s.1 x) (s'.1 x) ∂μ
      conj_inner_symm := fun s s' => integral_conj.symm.trans (congrArg _ (funext fun x => hConjSymm2 x _ _))
      re_inner_nonneg := fun s => (integral_nonneg fun x => nn x _).trans_eq (integral_re (it s s))
      add_left := fun s s' t => (congrArg _ (funext fun x => ad x _ _ _)).trans (integral_add (it s t) (it s' t))
      smul_left := fun s t r => (congrArg _ (funext fun x => hSmulLeft x r _ _)).trans (integral_const_mul _ _)
      definite := fun s h => by
        have e : ∫ x, (β x (s.1 x) (s.1 x)).re ∂μ = 0 := (integral_re (it s s)).trans ((congrArg _ h).trans (map_zero _))
        have z := ((Complex.continuous_re.comp (hContinuous15 _ s.2 _ s.2)).ae_eq_iff_eq μ continuous_zero).1
          ((integral_eq_zero_iff_of_nonneg (fun x => nn x _) (it s s).re).1 e)
        exact Subtype.ext (funext fun x => by_contra fun n => (hPosDef9 x _ n).ne' (congrFun z x)) }
  exact ⟨W, c.toNormedAddCommGroup, InnerProductSpace.ofCore c.toCore, LinearEquiv.refl ℂ W, fun _ _ => rfl⟩

theorem contDiffAt_clm_apply2 {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] {a : E → V →L[ℂ] V} {u : E → V} {y : E}
    (h : ContDiffAt ℝ ∞ a y) (h' : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (fun z => a z (u z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk h')

end ProjectiveVarieties2.OperatorModel.StandardPencilLemmas
