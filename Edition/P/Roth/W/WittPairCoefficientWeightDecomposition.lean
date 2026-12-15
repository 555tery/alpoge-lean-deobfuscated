/- Reading edition
Splits Witt monomials into two selected slots and their complement to control coefficient
weights and obtain a nonzero coefficient of minimal outside weight.
-/

module
public import P.Roth.W.WittTwoSlotCoefficientExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def outsidePart (α : WittMultiIndex fun _ : Fin N => m + 1) : WittMultiIndex fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def binaryPart (α : WittMultiIndex fun _ : Fin N => m + 1) : WittMultiIndex fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (pairVariableEmbedding m j₁ j₂ w)

variable {m j₁ j₂}

private theorem binary_part_apply (α : WittMultiIndex fun _ : Fin N => m + 1) (w : CoordIndex fun _ : Fin 2 => m + 1) :
    binaryPart m j₁ j₂ α w = α (pairVariableEmbedding m j₁ j₂ w) := rfl

private theorem binary_part_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    binaryPart m j₁ j₂ (α + β) = binaryPart m j₁ j₂ α + binaryPart m j₁ j₂ β := by
  ext w
  simp only [binary_part_apply, Finsupp.coe_add, Pi.add_apply]

private theorem binary_part_zero : binaryPart m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [binary_part_apply, Finsupp.coe_zero, Pi.zero_apply]

private theorem outside_part_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    outsidePart m j₁ j₂ (α + β) = outsidePart m j₁ j₂ α + outsidePart m j₁ j₂ β := by
  unfold outsidePart
  exact Finsupp.filter_add

private theorem outside_part_zero : outsidePart m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  unfold outsidePart
  exact Finsupp.filter_zero _

private theorem binary_witt_index_map_zero_of_eq_left (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    pairVariableEmbedding m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [pairVariableEmbedding, h]) rfl)

private theorem binary_witt_index_map_one_of_eq_right (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    pairVariableEmbedding m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [pairVariableEmbedding, h]) rfl)

private theorem binary_witt_index_map_slot_eq_left_or_right (w : CoordIndex fun _ : Fin 2 => m + 1) :
    (pairVariableEmbedding m j₁ j₂ w).1.1 = j₁ ∨ (pairVariableEmbedding m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [pairVariableEmbedding]
  · right; simp [pairVariableEmbedding]

private theorem binary_witt_index_map_injective2 (h12 : j₁ ≠ j₂) : Function.Injective (pairVariableEmbedding m j₁ j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem binary_part_single_of_eq_left (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₁) (k : ℕ) :
    binaryPart m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [binary_part_apply]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [binary_witt_index_map_zero_of_eq_left v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNonzero : pairVariableEmbedding m j₁ j₂ w ≠ v := fun e =>
      hw (binary_witt_index_map_injective2 h12 (e.trans (binary_witt_index_map_zero_of_eq_left v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem binary_part_single_of_eq_right (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₂) (k : ℕ) :
    binaryPart m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [binary_part_apply]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [binary_witt_index_map_one_of_eq_right v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hNonzero : pairVariableEmbedding m j₁ j₂ w ≠ v := fun e =>
      hw (binary_witt_index_map_injective2 h12 (e.trans (binary_witt_index_map_one_of_eq_right v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm hNonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem binary_part_single_of_outside (v : CoordIndex fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    binaryPart m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have hNonzero : pairVariableEmbedding m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact binary_witt_index_map_slot_eq_left_or_right w)
  simp [binary_part_apply, Finsupp.single_apply, hNonzero, Ne.symm hNonzero]

private theorem outside_part_single_of_inside (v : CoordIndex fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 = j₂) (k : ℕ) :
    outsidePart m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold outsidePart
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem outside_part_single_of_outside (v : CoordIndex fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    outsidePart m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold outsidePart
  exact Finsupp.filter_single_of_pos _ h

private theorem eq_of_binary_part_eq_of_outside_part_eq (h12 : j₁ ≠ j₂) {α β : WittMultiIndex fun _ : Fin N => m + 1}
    (hi : binaryPart m j₁ j₂ α = binaryPart m j₁ j₂ β) (ho : outsidePart m j₁ j₂ α = outsidePart m j₁ j₂ β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (pairVariableEmbedding m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (pairVariableEmbedding m j₁ j₂ ⟨(0, v.1.2), v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [binary_witt_index_map_zero_of_eq_left v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (pairVariableEmbedding m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (pairVariableEmbedding m j₁ j₂ ⟨(1, v.1.2), v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [binary_witt_index_map_one_of_eq_right v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [outsidePart, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomial_zero_one_eq_one {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ) (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_one_eq_mul {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section SeparatingPairs
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem split_off_binary_coordinates_X (v : CoordIndex fun _ : Fin N => m + 1) :
    pairVariableSplit m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [pairVariableSplit, aeval_X]

private theorem split_off_binary_monomial_single_one (h12 : j₁ ≠ j₂) (v : CoordIndex fun _ : Fin N => m + 1) (k : ℕ) :
    pairVariableSplit m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (binaryPart m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (outsidePart m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, split_off_binary_coordinates_X]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, binary_part_single_of_eq_left h12 v h1, outside_part_single_of_inside v (Or.inl h1),
      monomial_zero_one_eq_one, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, binary_part_single_of_eq_right h12 v h2, outside_part_single_of_inside v (Or.inr h2),
        monomial_zero_one_eq_one, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, binary_part_single_of_outside v (not_or.mpr ⟨h1, h2⟩), outside_part_single_of_outside v (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_one_eq_one, map_one, one_mul, X_pow_eq_monomial]

private theorem split_off_binary_monomial_one (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    pairVariableSplit m j₁ j₂ K (monomial α 1) =
      C (monomial (binaryPart m j₁ j₂ α) 1) * monomial (outsidePart m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [binary_part_zero, outside_part_zero, monomial_zero_one_eq_one, map_one, mul_one]
  | add α β hα hβ =>
    simp only [binary_part_add, outside_part_add, monomial_add_one_eq_mul, map_mul, hα, hβ]
    ring
  | single v k => exact split_off_binary_monomial_single_one h12 v k

private theorem split_off_binary_monomial (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) (c : K) :
    pairVariableSplit m j₁ j₂ K (monomial α c) =
      C (monomial (binaryPart m j₁ j₂ α) c) * monomial (outsidePart m j₁ j₂ α) 1 := by
  have e : (monomial α c : CoordPolynomial K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : pairVariableSplit m j₁ j₂ K (C c) = C (C c) := by
    simp only [pairVariableSplit, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, split_off_binary_monomial_one h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem binary_coefficient_eq_sum_support (h12 : j₁ ≠ j₂) (b : WittMultiIndex fun _ : Fin N =>
    m + 1) (P : CoordPolynomial K fun _ : Fin N => m + 1) :
    pairSplitCoeff m j₁ j₂ K b P = ∑ α ∈ P.support,
      if outsidePart m j₁ j₂ α = b then monomial (binaryPart m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold pairSplitCoeff
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [split_off_binary_monomial h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end SeparatingPairs

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem binary_index_weight_single (w : CoordIndex fun _ : Fin 2 => m + 1) (k : ℕ) :
    indexWeight p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
  simp [indexWeight, coordWeight, Finsupp.weight_single]

private theorem index_weight_eq_binary_add_outside (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (1 : Fin N → ℝ) α = indexWeight p (1 : Fin 2 → ℝ) (binaryPart m j₁ j₂ α) +
      (offPairWeight m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [indexWeight, offPairWeight, binary_part_zero]
  | add α β hα hβ =>
    simp only [indexWeight, offPairWeight, binary_part_add, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : indexWeight p (1 : Fin 2 → ℝ) (binaryPart m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [binary_part_single_of_eq_left h12 v h1]
        exact binary_index_weight_single _ k
      rw [hi]
      simp [indexWeight, offPairWeight, offPairCoordWeight, coordWeight, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : indexWeight p (1 : Fin 2 → ℝ) (binaryPart m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [binary_part_single_of_eq_right h12 v h2]
          exact binary_index_weight_single _ k
        rw [hi]
        simp [indexWeight, offPairWeight, offPairCoordWeight, coordWeight, Finsupp.weight_single, h2] <;> ring
      · rw [binary_part_single_of_outside v (not_or.mpr ⟨h1, h2⟩)]
        simp [indexWeight, offPairWeight, offPairCoordWeight, coordWeight, Finsupp.weight_single, h1, h2] <;> ring

private theorem coefficient_place_weight_outside_part (α : WittMultiIndex fun _ : Fin N => m + 1) :
    offPairWeight m j₁ j₂ p (outsidePart m j₁ j₂ α) = offPairWeight m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [outside_part_zero]
  | add α β hα hβ =>
    simp only [offPairWeight, outside_part_add, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [outside_part_single_of_inside v h]
      simp [offPairWeight, offPairCoordWeight, Finsupp.weight_single, h]
    · rw [outside_part_single_of_outside v h]
end Weights

theorem two_slot_coefficient_weight : TwoSlotCoefficientWeightSpec := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [binary_coefficient_eq_sum_support h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold exactWeight
      rw [monomial_mem_restrictSupport]
      left
      have hIndexWeightEqGamma : indexWeight p (1 : Fin N → ℝ) α = γ := by
        unfold exactWeight at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [index_weight_eq_binary_add_outside h12 α, ← coefficient_place_weight_outside_part, hb] at hIndexWeightEqGamma
      show indexWeight p (1 : Fin 2 → ℝ) (binaryPart m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, hMin2⟩ := P.support.exists_min_image (offPairWeight m j₁ j₂ p) ⟨d, mem_support_iff.mpr hd⟩
    refine ⟨outsidePart m j₁ j₂ α₀, fun v hV => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold outsidePart at hV
      rw [Finsupp.support_filter, Finset.mem_filter] at hV
      exact not_or.mp hV.2
    · rw [coefficient_place_weight_outside_part]
      exact hMin2 a ha
    · have e := congrArg (fun q : CoordPolynomial K fun _ : Fin 2 => m + 1 => q.coeff (binaryPart m j₁ j₂ α₀)) h0
      rw [binary_coefficient_eq_sum_support h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial, if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ hNonzero
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact hNonzero (eq_of_binary_part_eq_of_outside_part_eq h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end ArithmeticCore.Roth2.Subspace2
