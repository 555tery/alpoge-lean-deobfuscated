/- Reading edition
Proves the universal plane curve discriminant is homogeneous of degree 3(δ−1)² in the
coefficients, by tracking coefficient degrees through rows, derivatives, division parts
and 3×3 determinants.
-/

import P.GeometricBounds.P.PlaneCurveDiscriminantMatrix

noncomputable section

open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.DiscriminantHomogeneity

open PlaneCurveDiscriminant

variable {R : Type*} [CommRing R]

private theorem lt_at_pivot_index {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : pivotIndex3 α μ = j) : α j < μ j := by
  unfold pivotIndex3 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem division_part_homogeneous {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (deriv_entry n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold deriv_entry
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := lt_at_pivot_index (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem det_homogeneous_of_columns {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem disc_row_poly_homogeneous {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : DiscRowIndex δ) :
    (discRowPoly δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold adjointExponents at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [discRowPoly]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [discRowPoly]
    have := det_homogeneous_of_columns (M := derivMatrix2 (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => division_part_homogeneous (by omega) _ j)
    convert this using 1
    omega

private def CoeffsHomogeneous (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem CoeffsHomogeneous.add (hp : CoeffsHomogeneous k p) (hq : CoeffsHomogeneous k q) :
    CoeffsHomogeneous k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem CoeffsHomogeneous.sub2 (hp : CoeffsHomogeneous k p) (hq : CoeffsHomogeneous k q) :
    CoeffsHomogeneous k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem CoeffsHomogeneous.mul (hp : CoeffsHomogeneous k p) (hq : CoeffsHomogeneous l q) :
    CoeffsHomogeneous (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem coeff_homogeneous_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, CoeffsHomogeneous k (f i)) : CoeffsHomogeneous k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem coeff_homogeneous_monomial {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : CoeffsHomogeneous k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem CoeffsHomogeneous.pderiv_closed (hp : CoeffsHomogeneous k p) (i : Fin 3) :
    CoeffsHomogeneous k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine coeff_homogeneous_sum _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine coeff_homogeneous_monomial ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem CoeffsHomogeneous.coeff_homogeneous_of_transformed_poly (hp : CoeffsHomogeneous k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : CoeffsHomogeneous k (deriv_entry n α p j) := by
  unfold PlaneCurveDiscriminant.deriv_entry
  refine coeff_homogeneous_sum _ _ fun μ _ => ?_
  split_ifs
  · exact coeff_homogeneous_monomial (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem coeff_homogeneous_det
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, CoeffsHomogeneous 1 (M i j)) : CoeffsHomogeneous 3 M.det := by
  rw [det_fin_three]
  refine CoeffsHomogeneous.sub2 (CoeffsHomogeneous.add (CoeffsHomogeneous.add
    (CoeffsHomogeneous.sub2 (CoeffsHomogeneous.sub2 ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem universal_form_coeff_homogeneous (δ : ℕ) : CoeffsHomogeneous 1 (genericForm δ) :=
  coeff_homogeneous_sum _ _ fun _ _ => coeff_homogeneous_monomial (isHomogeneous_X _ _)

private def rowWeight {δ : ℕ} : DiscRowIndex δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem disc_row_coeff_homogeneous (δ : ℕ) (r : DiscRowIndex δ) :
    CoeffsHomogeneous (rowWeight r) (discRowPoly δ (genericForm δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (coeff_homogeneous_monomial (s := β.1) (isHomogeneous_one _ _)).mul
      ((universal_form_coeff_homogeneous δ).pderiv_closed i)
    simpa [discRowPoly, rowWeight] using this
  · exact coeff_homogeneous_det fun i j => ((universal_form_coeff_homogeneous δ).pderiv_closed i).coeff_homogeneous_of_transformed_poly _ _ _

private theorem sum_row_degrees {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, rowWeight (colRowEquiv δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (colRowEquiv δ) rowWeight, Fintype.sum_sum_type]
  simp only [rowWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, card_adjointExponents, card_monomials_of_degree]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem discriminant_poly_homogeneous {δ : ℕ} (hδ : 2 ≤ δ) :
    (discriminantPoly δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((squareSylvester δ (genericForm δ)) c γ).IsHomogeneous
      (rowWeight (colRowEquiv δ c)) :=
    fun c γ => disc_row_coeff_homogeneous δ (colRowEquiv δ c) γ.1
  rw [← sum_row_degrees hδ]
  unfold discriminantPoly
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => squareSylvester δ (genericForm δ) (σ i) i)
    (fun i => rowWeight (colRowEquiv δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => rowWeight (colRowEquiv δ c))] at this

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.DiscriminantHomogeneity
