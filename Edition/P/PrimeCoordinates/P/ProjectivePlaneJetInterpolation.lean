/- Reading edition
Constructs homogeneous ternary polynomials whose jets along chart matrices are congruent
to one or zero modulo Xᵠ, giving indicator jets at points and dual interpolation matrices.
-/

module

public import P.PrimeCoordinates.H.HomogeneousJetCoefficientMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K]

theorem jets_inverse_rows {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    jets H (ratio_scalar_descends (H⁻¹ 0)) = X * C X ∧ jets H (ratio_scalar_descends (H⁻¹ 1)) = X ∧
        jets H (ratio_scalar_descends (H⁻¹ 2)) = 1 := by
  have h : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r =>
    congrFun (Matrix.nonsing_inv_mul H hH.isUnit) r
  simp [jets_linear_form, h]

theorem dvd_mul_sub_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact dvd_add (hb.mul_left a) ha

theorem exists_homogeneous_jet_one_zero {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : TernaryPolynomial K, u.IsHomogeneous q ∧ X ^ q ∣ jets H u - 1 ∧ X ∣ jets H' u := by
  refine ⟨ratio_scalar_descends (H⁻¹ 2) ^ q - (ratio_scalar_descends (H⁻¹ 2) - ratio_scalar_descends l) ^ q, ?_, ?_, ?_⟩
  · refine (linearForm_pow_homogeneous _ q).sub ?_
    simpa using ((linearForm_homogeneous _).sub (linearForm_homogeneous l)).pow q
  · simp only [map_sub, _root_.map_pow, (jets_inverse_rows hH).2.2, one_pow, sub_sub_cancel_left, dvd_neg, jets_linear_form H l, h₁,
      C_1, sub_add_cancel_left]
    exact pow_dvd_pow_of_dvd (dvd_neg.2 (dvd_mul_right _ _)) q
  · have h := map_dvd (jets H') (sub_dvd_pow_sub_pow (ratio_scalar_descends (H⁻¹ 2)) (ratio_scalar_descends (H⁻¹ 2) -
      ratio_scalar_descends l) q)
    rw [sub_sub_cancel, jets_linear_form, h₀, C_0, C_0, zero_add] at h
    exact (dvd_mul_right _ _).trans h

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (pairwise_first_rows_independent : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH pairwise_first_rows_independent

theorem exists_homogeneous_jet_indicator (q : ℕ) (x : P) : ∃ u : TernaryPolynomial K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ jets (H y) u - if y = x then 1 else 0 := by
  have h : ∀ y, ∃ u : TernaryPolynomial K, y ≠ x → u.IsHomogeneous q ∧ X ^ q ∣ jets (H x) u - 1 ∧ X ∣ jets (H y) u := fun y => by
    by_cases hy : y = x
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨l, h₁, h₀⟩ := pairwise_first_rows_independent x y (Ne.symm hy)
      obtain ⟨u, hu⟩ := exists_homogeneous_jet_one_zero (hH x) h₁ h₀ q
      exact ⟨u, fun _ => hu⟩
  choose u hu using h
  refine ⟨∏ y ∈ Finset.univ.erase x, u y ^ q, ?_, fun y => ?_⟩
  · have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => u y ^ q) (fun _ => q * q)
      fun y hy => (hu y (Finset.ne_of_mem_erase hy)).1.pow q
    simpa using this
  rw [map_prod]
  split_ifs with hy
  · subst hy
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => dvd_mul_sub_one) (by simp) fun w hw => ?_
    rw [_root_.map_pow]
    exact (hu w (Finset.ne_of_mem_erase hw)).2.1.trans (sub_one_dvd_pow_sub_one _ q)
  · rw [sub_zero]
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩))
    rw [_root_.map_pow]
    exact pow_dvd_pow_of_dvd (hu y hy).2.2 q

theorem exists_dual_jet_matrices (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (WittMultiIndex n) (JetCoeffIndex q) K, ∀ x y, monomialJetMatrix (H x) q n * S y = if x = y then 1 else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  choose u hu hu' using exists_homogeneous_jet_indicator hH pairwise_first_rows_independent q
  let F : P → JetCoeffIndex q → TernaryPolynomial K := fun y a => u y * rowFormProduct (H y)⁻¹ ![a.2, a.1 - a.2, q + s - a.1]
  have hom : ∀ y a, (F y a).IsHomogeneous ((Fintype.card P - 1) * (q * q) + q + s) := fun y a => by
    have := a.1.2
    have := a.2.2
    rw [add_assoc]
    refine (hu y).mul (rowFormProduct_homogeneous _ ⟨_, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩⟩)
    rw [Fin.sum_univ_three]
    change (a.2 : ℕ) + (a.1 - a.2) + (q + s - a.1) = q + s
    omega
  refine ⟨fun y => coefficientMatrix (F y) _, fun x y => ?_⟩
  rw [monomialJetMatrix_mul_coeffMatrix _ _ (hom y)]
  ext a b
  have h := X_pow_dvd_iff.1 ((hu' y x).mul_right (jets (H x) (rowFormProduct (H y)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]))) a.1 a.1.2
  rw [sub_mul, ← map_mul, coeff_sub, sub_eq_zero] at h
  rw [jetCoeffMatrix, h]
  split_ifs with hxy
  · subst hxy
    have e : jets (H x) (rowFormProduct (H x)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      obtain ⟨h₀, h₁, h₂⟩ := jets_inverse_rows (hH x)
      simp only [rowFormProduct, Fin.prod_univ_three, map_mul, _root_.map_pow, h₀, h₁, h₂, one_pow, mul_one, mul_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm (X ^ _), mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 b.2.2)]
    obtain ⟨d, i⟩ := a
    obtain ⟨d', i'⟩ := b
    rw [one_mul, e, coeff_C_mul_X_pow]
    by_cases hd : d = d'
    · subst hd
      simp [Matrix.one_apply, coeff_X_pow, Fin.ext_iff]
    · simp [hd, Fin.val_ne_of_ne hd]
  · simp

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
