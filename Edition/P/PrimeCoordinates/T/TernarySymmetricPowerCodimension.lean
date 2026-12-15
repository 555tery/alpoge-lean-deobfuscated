/- Reading edition
Expands homogeneous ternary polynomials into monomials, proves the reversed multiplication
law for symmetric power matrices, and counts multiindices to derive a filtration
codimension formula.
-/

module

public import P.PrimeCoordinates.I.IntegerFiltrationCodimensionSums
public import P.Auxiliary.C.CoordinateBlockSubmoduleDimensions

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ}

abbrev TernaryPolynomial (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def ratio_scalar_descends (l : Fin 3 → K) : TernaryPolynomial K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def rowFormProduct (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, ratio_scalar_descends (g r) ^ m r
def degree_le_of_bounded_shear (K : Type) [Field K] (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, MvPolynomial.X r ^ m r
def coefficientMatrix {ι : Type} (f : ι → TernaryPolynomial K) (n : ℕ) : Matrix (WittMultiIndex n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem symPow_eq_coefficientMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : homogeneousSubstitutionMatrix g n =
    coefficientMatrix (fun m : WittMultiIndex n => rowFormProduct g m.1) n :=
  rfl

theorem sum_exponents_eq (m : WittMultiIndex n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem prod_X_pow_eq_monomial2 (m : Fin 3 → ℕ) : degree_le_of_bounded_shear K m =
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [degree_le_of_bounded_shear]

theorem linearForm_homogeneous (l : Fin 3 → K) : (ratio_scalar_descends l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem linearForm_pow_homogeneous (l : Fin 3 → K) (j : ℕ) : (ratio_scalar_descends l ^ j).IsHomogeneous j := by
  simpa using (linearForm_homogeneous l).pow j

theorem rowFormProduct_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : WittMultiIndex n) : (rowFormProduct g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => ratio_scalar_descends (g r) ^ m.1 r) m.1
    fun r _ => linearForm_pow_homogeneous (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem homogeneous_expansion {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    F = ∑ m : WittMultiIndex n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • degree_le_of_bounded_shear K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, prod_X_pow_eq_monomial2, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : WittMultiIndex n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem sum_linearMap_monomial_coeff (T : TernaryPolynomial K →ₗ[K] K) {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    ∑ m : WittMultiIndex n, T (degree_le_of_bounded_shear K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [homogeneous_expansion hF]
  simp [mul_comm]

theorem aeval_prod_X_pow {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (degree_le_of_bounded_shear K m) = ∏ r, f r ^ m r := by
  simp [degree_le_of_bounded_shear]

theorem aeval_linearForm_eq_vecMul (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => ratio_scalar_descends (γ r)) (ratio_scalar_descends l) = ratio_scalar_descends (Matrix.vecMul l γ) := by
  simp only [ratio_scalar_descends, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem symPow_mul_rev (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : homogeneousSubstitutionMatrix (g * γ) n =
    homogeneousSubstitutionMatrix γ n * homogeneousSubstitutionMatrix g n := by
  ext m m'
  have h := sum_linearMap_monomial_coeff ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => ratio_scalar_descends (γ r)).toLinearMap) (rowFormProduct_homogeneous g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_prod_X_pow, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [rowFormProduct, map_prod, _root_.map_pow, aeval_linearForm_eq_vecMul]
  rfl

theorem symPow_one (n : ℕ) : homogeneousSubstitutionMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : rowFormProduct (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = degree_le_of_bounded_shear K m'.1 := by
    simp [rowFormProduct, degree_le_of_bounded_shear, ratio_scalar_descends, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [symPow_eq_coefficientMatrix, coefficientMatrix, this, prod_X_pow_eq_monomial2, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem symPow_comap_bot_of_det_ne_zero {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    comap2 (homogeneousSubstitutionMatrix g n) (⊥ : M.Sub (WittMultiIndex n)) = ⊥ :=
  comap_bot_of_leftInverse (s := homogeneousSubstitutionMatrix g⁻¹ n) (by rw [← symPow_mul_rev,
      Matrix.mul_nonsing_inv g hg.isUnit, symPow_one])

theorem sum_first_exponent (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : WittMultiIndex n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := sum_exponents_eq m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := sum_exponents_eq m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_multiIndex_eq_choose (n : ℕ) : (Fintype.card (WittMultiIndex n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_first_exponent (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, sum_range_cast_eq_half_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem codim_symPow_integer_steps {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R)
    (hn : 2 * R ≤ n + 1) :
    size2 (⊤ : M.Sub (WittMultiIndex n)) - size2 (transformedStepSubmodule g z R n) =
        (n + 1) * linearMomentDeficit z R - quadraticMomentDeficit z R := by
  have h := triangular_step_codim_sum_eq hz hn
  rw [← sum_first_exponent fun j => M.mass2 - size2 (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [transformedStepSubmodule, PolynomialTruncation.dim_map_of_comap_bot (symPow_comap_bot_of_det_ne_zero hg n),
      rank_sigmaTensor, dim_top]
  simpa using h

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
