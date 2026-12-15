import RationalAbc.Elimination.WittCharacterSlotGrading
import RationalAbc.Elimination.WittTranslationRepresentation

/-!
# Finite coefficient representations of the additive Witt group

Project 11, P.M62496:27–38, P.M21505:28–50,67–89 and
P.M62172:58–67. Original mathematics: Alpöge–Anonymous–Claude.

The source's representation hypothesis is retained for a general
K-algebra E, not just endomorphisms. The multiplication identity
uses the original dual-polynomial and separation-by-duals argument.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

-- P.M62496:27
def wittRepresentationEval (t : WittMultiIndex dep →₀ E)
    (y : WittFamily p ι K) : E :=
  t.sum fun I x => evalWitt K dep y (monomial I 1) • x

-- P.M62496:30
variable (p K) in
structure WittCoefficientRepresentation (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ x y : WittFamily p ι K,
    wittRepresentationEval t (x + y) = wittRepresentationEval t x * wittRepresentationEval t y

-- P.M62496:37
variable (p K) in
def wittRepresentationSlotSpan [DecidableEq ι] (t : WittMultiIndex dep →₀ E)
    (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (slotDegree p I) ∧ x = t I}

variable {t : WittMultiIndex dep →₀ E}

-- P.M21505:28
def wittDualPolynomial (t : WittMultiIndex dep →₀ E)
    (φ : Module.Dual K E) : WittCoordinatePolynomial K dep :=
  ∑ I ∈ t.support, monomial I (φ (t I))

-- P.M21505:30
theorem wittDualPolynomial_coeff (φ : Module.Dual K E) (I : WittMultiIndex dep) :
    (wittDualPolynomial t φ).coeff I = φ (t I) := by
  classical
  rw [wittDualPolynomial, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

-- P.M21505:38
theorem wittDualPolynomial_support (φ : Module.Dual K E) :
    (wittDualPolynomial t φ).support ⊆ t.support := fun I hI => by
  rw [MvPolynomial.mem_support_iff, wittDualPolynomial_coeff] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

-- P.M21505:43
omit [Fact p.Prime] in
theorem eval_wittDualPolynomial (φ : Module.Dual K E) (y : WittFamily p ι K) :
    evalWitt K dep y (wittDualPolynomial t φ) = φ (wittRepresentationEval t y) := by
  rw [evalWitt_sum_coefficients y _ (wittDualPolynomial_support φ),
    wittRepresentationEval, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by
    rw [wittDualPolynomial_coeff, map_smul, smul_eq_mul, Algebra.algebraMap_self_apply, mul_comm]

-- P.M21505:47
theorem mapFamily_self (y : WittFamily p ι K) :
    mapFamily (algebraMap K K) y = y := by
  funext l
  ext j
  simp [mapFamily]

variable [Infinite K]

-- P.M21505:67
theorem WittCoefficientRepresentation.translate_dual (h : WittCoefficientRepresentation p K t)
    (φ : Module.Dual K E) (y : WittFamily p ι K) :
    wittTranslation y (wittDualPolynomial t φ) =
      wittDualPolynomial t (φ ∘ₗ LinearMap.mulLeft K (wittRepresentationEval t y)) :=
  witt_evaluation_ext (p := p) fun x => by
    rw [eval_wittTranslation, eval_wittDualPolynomial, eval_wittDualPolynomial,
      add_comm x y, h.add]
    rfl

-- P.M21505:73
theorem WittCoefficientRepresentation.derivative_dual (h : WittCoefficientRepresentation p K t)
    (φ : Module.Dual K E) (J : WittMultiIndex dep) :
    wittDerivative p K J (wittDualPolynomial t φ) =
      wittDualPolynomial t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  witt_evaluation_ext (p := p) fun y => by
    rw [← evalWitt_derivative y J (wittDualPolynomial t φ)]
    change (evalWitt K dep
      (mapFamily (algebraMap K (WittCoordinatePolynomial K dep)) y +
        wittVariables p dep K) (wittDualPolynomial t φ)).coeff J = _
    rw [add_comm, ← show wittTranslation y (wittDualPolynomial t φ) =
      evalWitt K dep (wittVariables p dep K +
        mapFamily (algebraMap K (WittCoordinatePolynomial K dep)) y)
        (wittDualPolynomial t φ) from rfl,
      h.translate_dual, wittDualPolynomial_coeff, eval_wittDualPolynomial]
    rfl

-- P.M21505:79
theorem WittCoefficientRepresentation.coefficient_mul (h : WittCoefficientRepresentation p K t)
    (I J : WittMultiIndex dep) :
    t I * t J = ∑ L ∈ t.support, integralWittStructureConstant p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := derivative_coefficient_sum_integral (p := p) I J
    (wittDualPolynomial t φ) (wittDualPolynomial_support φ)
  rw [h.derivative_dual, wittDualPolynomial_coeff] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [wittDualPolynomial_coeff, map_zsmul]

-- P.M62172:62
theorem WittCoefficientRepresentation.mul_mem_slotSpan [DecidableEq ι]
    (h : WittCoefficientRepresentation p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ wittRepresentationSlotSpan p K t S)
    (hy : y ∈ wittRepresentationSlotSpan p K t S') :
    x * y ∈ wittRepresentationSlotSpan p K t S'' := by
  refine mul_mem_span_of_products ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
  rw [h.coefficient_mul]
  exact integralWittStructureConstant_sum_mem I J _
    fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hJ, rfl⟩

end RationalAbcReading.Elimination
