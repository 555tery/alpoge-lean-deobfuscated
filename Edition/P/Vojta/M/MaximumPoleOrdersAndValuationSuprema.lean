/- Reading edition
Defines the maximum negative order among nonzero coordinates, proves its support is
finite, and relates it to logarithms of valuation suprema.
-/

import P.Vojta.H.HeightGapIntegralityCertificates

noncomputable section
namespace ArithmeticCore.Vojta.ValuationHeights2
open ValuedFunctionFields
open scoped NNReal Classical IntermediateField

section Ord
variable (uniformThetaSelfBound : FunctionFieldInputs) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)
include uniformThetaSelfBound

theorem ord_one3 : P.order3 1 = 0 := by
  have := uniformThetaSelfBound.valZero k F P 1 one_ne_zero
  rwa [map_one] at this

theorem ord_mul6 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.order3 (a * b) = P.order3 a + P.order3 b :=
  uniformThetaSelfBound.existence3 k F P a b ha hb

theorem ord_pow4 {a : F} (ha : a ≠ 0) (n : ℕ) : P.order3 (a ^ n) = n * P.order3 a := by
  induction n with
  | zero => rw [pow_zero, ord_one3 uniformThetaSelfBound P]; simp
  | succ n ih =>
    rw [pow_succ, ord_mul6 uniformThetaSelfBound P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem ord_inv4 {a : F} (ha : a ≠ 0) : P.order3 a⁻¹ = -P.order3 a := by
  have := ord_mul6 uniformThetaSelfBound P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, ord_one3 uniformThetaSelfBound P] at this
  linarith

theorem ord_div3 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.order3 (a / b) = P.order3 a - P.order3 b := by
  rw [div_eq_mul_inv, ord_mul6 uniformThetaSelfBound P ha (inv_ne_zero hb), ord_inv4 uniformThetaSelfBound P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_nz_iff {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def maxPoleOrder (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : Place5 k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, mem_nz_iff.2 hi⟩) fun i => -P.order3 (a i)

theorem neg_order_le_max_pole_order (a : Fin r → F) (h) (P : Place5 k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.order3 (a i) ≤ maxPoleOrder a h P :=
  Finset.le_sup' (fun i => -P.order3 (a i)) (mem_nz_iff.2 hi)

theorem max_pole_order_le (a : Fin r → F) (h) (P : Place5 k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.order3 (a i) ≤ m) :
    maxPoleOrder a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (mem_nz_iff.1 hi)

theorem finite_support_max_pole_order (uniformThetaSelfBound : FunctionFieldInputs) [IsCurveFunctionField k F] (a : Fin r → F) (h) :
    (Function.support (maxPoleOrder (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : Place5 k F | a i ≠ 0 ∧ P.order3 (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (uniformThetaSelfBound.finiteSupport2 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.order3 (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.order3 (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, hPivotNeZero⟩ := id h
  apply le_antisymm
  · exact max_pole_order_le a h P fun i hi => by rw [hz i hi]; simp
  · have := neg_order_le_max_pole_order a h P hPivotNeZero
    rw [hz i0 hPivotNeZero] at this
    simpa using this

theorem finsupp_sum_eq_sum_of_support_subset {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem exists_real_finsupp_preserving_sum {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem valuation_pos_of_ne_zero3 {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def bottomStage : FiniteIntermediateField L t := ⟨⊥, inferInstance⟩

theorem log_sup_eq_max_pole_order_mul (growthProp : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (π : NormalizedPlace L t → Place5 L N.1)
    (hValEq : ∀ b (a : N.1), size2 (b.1 a) = (π b).order3 a * b.positiveOrderInf N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : NormalizedPlace L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (maxPoleOrder a h (π b) : ℝ) * b.positiveOrderInf N := by
  obtain ⟨hu, -, -⟩ := growthProp.exists_local_uniformizer_pow_factorization N b
  obtain ⟨hInvJNonneg, hApply5⟩ := id h
  haveI : Nonempty (Fin r) := ⟨hInvJNonneg⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have hNonzero : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => valuation_pos_of_ne_zero3 b.1 (hNonzero j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos hInvJNonneg hApply5).trans_le (hmax hInvJNonneg)
    rw [h0] at this
    simp at this
  have hlog : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).order3 (a j) : ℝ) * b.positiveOrderInf N :=
    fun j _ => by
      have := hValEq b (a j)
      unfold size2 at this
      linarith
  rw [← hi, hlog i hai]
  have hD : maxPoleOrder a h (π b) = -(π b).order3 (a i) := by
    apply le_antisymm
    · apply max_pole_order_le
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [hlog j hj, hlog i hai] at h1
      have h2 : -((π b).order3 (a j) : ℝ) ≤ -((π b).order3 (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact neg_order_le_max_pole_order a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end ValuationHeights2
end ArithmeticCore.Vojta
