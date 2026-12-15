/- Reading edition
Shows that a predicate on an ultraproduct field is closed under addition, multiplication,
negation, inversion, and rational casts under height axioms, packaging its carrier as a
subfield.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField Module StatementData Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma eventually_le_mul_of_tendsto_at_top (hIndexJ : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [hIndexJ.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma sublinear_height_add (height : DegreeEstimates) (hIndexJ : Tendsto J U atTop) (𝔸 : BoundedUltraproduct U J F) {x y : 𝔸.L}
    (hx : 𝔸.SmallHeight x) (hy : 𝔸.SmallHeight y) : 𝔸.SmallHeight (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    eventually_le_mul_of_tendsto_at_top hIndexJ 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma sublinear_height_mul (height : DegreeEstimates) (𝔸 : BoundedUltraproduct U J F) {x y : 𝔸.L}
    (hx : 𝔸.SmallHeight x) (hy : 𝔸.SmallHeight y) : 𝔸.SmallHeight (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma sublinear_height_neg (height : DegreeEstimates) (value : PlaceResidueProperties) (𝔸 : BoundedUltraproduct U J F) {x : 𝔸.L}
    (hx : 𝔸.SmallHeight x) : 𝔸.SmallHeight (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma sublinear_height_inv (height : DegreeEstimates) (value : PlaceResidueProperties) (𝔸 : BoundedUltraproduct U J F) {x : 𝔸.L}
    (hx : 𝔸.SmallHeight x) : 𝔸.SmallHeight x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma sublinear_height_ratCast (height : DegreeEstimates) (value : PlaceResidueProperties) (hIndexJ : Tendsto J U atTop)
    (𝔸 : BoundedUltraproduct U J F) (q : ℚ) : 𝔸.SmallHeight (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, eventually_le_mul_of_tendsto_at_top hIndexJ C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem exists_sublinear_height_subfield : BoundSubfieldOfHeightsAndValues := by
  intro height value U J F _ _ 𝔸 hIndexJ
  refine ⟨{ carrier := {x | 𝔸.SmallHeight x}
            mul_mem' := fun hx hy => sublinear_height_mul height 𝔸 hx hy
            one_mem' := by simpa using sublinear_height_ratCast height value hIndexJ 𝔸 1
            add_mem' := fun hx hy => sublinear_height_add height hIndexJ 𝔸 hx hy
            zero_mem' := by simpa using sublinear_height_ratCast height value hIndexJ 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact sublinear_height_ratCast height value hIndexJ 𝔸 q
            inv_mem' := fun _ hx => sublinear_height_inv height value 𝔸 hx }, fun _ => Iff.rfl⟩

end ArithmeticCore.V.AbcCriteria.Assumptions2
