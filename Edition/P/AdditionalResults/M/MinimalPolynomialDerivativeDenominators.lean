/- Reading edition
Shows that multiplying a function regular wherever x is regular by the minimal polynomial
derivative at y places it in k[x,y] under the stated generation and regularity hypotheses.
-/

module
public import P.AdditionalResults.I.IntegralityViaPlaceValuations

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable {x : F} (hx : IsSeparatingElement k x)
include hx

theorem derivative_minpoly_mul_mem_adjoin {y : F} (hy : ∀ P : Place2 k F, 0 ≤ P.ord2 x → 0 ≤ P.ord2 y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : Place2 k F, 0 ≤ P.ord2 x → 0 ≤ P.ord2 f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := finite_dimensional_over_parameter hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have hYIntegralAdjoin : IsIntegral (Algebra.adjoin k {x}) y := (isIntegral_adjoin_iff_valuation_nonneg hx y).mpr hy
  have hFIntegralAdjoin : IsIntegral (Algebra.adjoin k {x}) f := (isIntegral_adjoin_iff_valuation_nonneg hx f).mpr hf
  have hYIntegralField : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have hAdjoinEqTop : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hYIntegralField.isAlgebraic, hAdjoinEqTop]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop hYIntegralAdjoin
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure hYIntegralAdjoin ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (hFIntegralAdjoin.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have hMinpolyDerivNeZero : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hMinpolyDerivNeZero, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end FunctionFields
