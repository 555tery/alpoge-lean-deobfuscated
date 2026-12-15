/- Reading edition
Derives the bounded model statement from a differential model by choosing a transcendental
t and nonzero s with s and t·s regular differential coefficients, using genus at least
two.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField

namespace BoundedModelOfDifferentialModel

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem transcendental_div_of_linear_independent (hReduction : IsCurveFunctionField k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := hReduction.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem exists_transcendental_regular_pair (hsmooth : RegularDualBasisExistence) (hSpan : DifferentialBasisProperties)
    (hReduction : IsCurveFunctionField k K)
    (hg : 2 ≤ genus2 k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ IsRegularDifferentialCoeff k t s ∧
        IsRegularDifferentialCoeff k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := hReduction.1
  obtain ⟨𝓑, hBasis10, hClosed19⟩ := hsmooth k K hReduction t₀ ht₀
  obtain ⟨hli, -, -, hcard, hActBij⟩ := hSpan k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard hClosed19]; omega)
  have hNondeg : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := hNondeg.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have hStepError : Transcendental k t := transcendental_div_of_linear_independent hReduction hNondeg
  obtain ⟨𝓒, hSmooth12, hCDef5⟩ := hsmooth k K hReduction t hStepError
  obtain ⟨-, -, -, -, hbij⟩ := hSpan k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [hSmooth12] at hs
  refine ⟨t, s, hStepError, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (hActBij.1 ?_)
    simp only [hBasis10, ← hs, zero_smul]
  · unfold IsRegularDifferentialCoeff; rw [hs, ← hBasis10]; exact hClosed19 a
  · unfold IsRegularDifferentialCoeff
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← hBasis10]
    exact hClosed19 b

end BoundedModelOfDifferentialModel

open BoundedModelOfDifferentialModel in
theorem bounded_model_of_differential_model : BoundedModelOfDifferentialModel := by
  intro hsmooth hSpan n hHomog10 k K _ _ _ _ hReduction hg
  obtain ⟨t, s, hStepError, hs, hreg, hRegular9⟩ := exists_transcendental_regular_pair hsmooth hSpan hReduction hg
  obtain ⟨𝓑, hBasis10, hClosed19⟩ := hsmooth k K hReduction t hStepError
  obtain ⟨hli, -, -, hcard, -⟩ := hSpan k K 𝓑
  let e : Fin (genus2 k K) ≃ 𝓑.Index2 := (Fintype.equivFinOfCardEq (hcard hClosed19).symm).symm
  obtain ⟨_, G, -, hImported, hdeg, -⟩ := hHomog10 k K hReduction t s hStepError hs hreg hRegular9 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => hBasis10 ▸ hClosed19 (e a))
  exact ⟨G, t, _, hImported, hdeg⟩

end ArithmeticResults.Curves2
