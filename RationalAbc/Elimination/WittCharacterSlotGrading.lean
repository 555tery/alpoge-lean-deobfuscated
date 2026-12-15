import RationalAbc.Elimination.WittCharacterDerivative
import RationalAbc.Elimination.WittCharacterCriterion
import RationalAbc.Elimination.WittDerivativeBaseChange

/-!
# Slot-degree grading of multiplicative Witt polynomials

Project 11, P.M81871:21–24,31–44,91–106 and P.M62172:21–22,30–37.
Original mathematics: Alpöge–Anonymous–Claude.
The source's integral structure constants and joint slot-degree equality
are retained; the previously translated coefficient sum is used to
recover the original integer-scalar form.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M81871 · w398588
theorem integralWittStructureConstant_slotDegree [DecidableEq ι]
    {I J L : WittMultiIndex dep}
    (h : integralWittStructureConstant p I J L ≠ 0) :
    slotDegree p L = slotDegree p I + slotDegree p J := by
  obtain ⟨b, hb, hw⟩ := support_derivative
    (p := p) (MvPolynomial.mem_support_iff.mpr h)
  have hb' : b = L := Finset.mem_singleton.mp (support_monomial_subset hb)
  rwa [hb'] at hw

-- Project 11 · P.M81871 · w198682
theorem derivative_coefficient_sum_integral {A : Type} [CommRing A]
    (I J : WittMultiIndex dep) (Q : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    (wittDerivative p A J Q).coeff I =
      ∑ L ∈ s, integralWittStructureConstant p I J L • Q.coeff L := by
  rw [derivative_coefficient_sum I J Q hs]
  exact Finset.sum_congr rfl fun L _ => by
    rw [wittStructureConstant_cast, zsmul_eq_mul]

-- Project 11 · P.M81871 · w438820
theorem mul_mem_span_of_products {K E : Type} [CommRing K] [Ring E]
    [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have hm := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hm
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

-- Project 11 · P.M81871 · w406220
theorem integralWittStructureConstant_sum_mem [DecidableEq ι]
    {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : WittMultiIndex dep)
    (s : Finset (WittMultiIndex dep)) {t : WittMultiIndex dep → E}
    (h : ∀ L, slotDegree p L = slotDegree p I + slotDegree p J → t L ∈ M) :
    ∑ L ∈ s, integralWittStructureConstant p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : integralWittStructureConstant p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (integralWittStructureConstant_slotDegree h0)) _

variable [DecidableEq ι]

-- Project 11 · P.M62172 · w322549
variable (p) in
def wittCharacterSlotSpan (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (T : WittCoordinatePolynomial A dep)
    (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

-- Project 11 · P.M62172 · w190906.v681293
theorem WittMultiplicativePolynomial.mul_mem_slotSpan
    [Fintype ι] (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] {T : WittCoordinatePolynomial A dep}
    (h : WittMultiplicativePolynomial p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ wittCharacterSlotSpan p K T w)
    (hy : y ∈ wittCharacterSlotSpan p K T w') :
    x * y ∈ wittCharacterSlotSpan p K T (w + w') := by
  refine mul_mem_span_of_products ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := derivative_coefficient_sum_integral (p := p) I J T (Finset.Subset.refl _)
  rw [h.derivative_eq_coeff_mul, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact integralWittStructureConstant_sum_mem I J _
    fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

end RationalAbcReading.Elimination
