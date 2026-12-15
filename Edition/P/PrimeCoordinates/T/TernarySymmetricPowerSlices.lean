/- Reading edition
Shows how ternary symmetric power matrices act on raised multiindices and reduces their
action on fixed exponent slices to binary symmetric powers for permuted block matrices.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace GradedReduction
open LocalModels MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem sum_exponents_eq_degree (m : WittMultiIndex n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : WittMultiIndex n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def to_exp_poly (m : WittMultiIndex n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem toFinsupp_apply3 (m : WittMultiIndex n) (i : Fin 3) : to_exp_poly m i = m.1 i := rfl

theorem toFinsupp_injective2 : Function.Injective (to_exp_poly : WittMultiIndex n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem toFinsupp_degree (m : WittMultiIndex n) : (to_exp_poly m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact sum_exponents_eq_degree m

theorem sum_permuted_exponents (σ : Equiv.Perm (Fin 3)) (m : WittMultiIndex n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := sum_exponents_eq_degree m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem eq_sum_monomial_of_homogeneous {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : WittMultiIndex n, monomial (to_exp_poly m) (f.coeff (to_exp_poly m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : WittMultiIndex n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : to_exp_poly m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (toFinsupp_injective2 (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, toFinsupp_degree])]

def ratio_scalar_descends (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def mapVector (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, ratio_scalar_descends g r ^ a r

theorem symPow_apply_eq_coeff (g : Matrix (Fin 3) (Fin 3) K) (m m' : WittMultiIndex n) :
    homogeneousSubstitutionMatrix g n m m' = (mapVector g m'.1).coeff (to_exp_poly m) := rfl

theorem linearForm_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (ratio_scalar_descends g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem rowFormProduct_homogeneous2 (g : Matrix (Fin 3) (Fin 3) K) (m : WittMultiIndex n) : (mapVector g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => ratio_scalar_descends g r ^ m.1 r) m.1 fun r _ => by
    simpa using (linearForm_homogeneous g r).pow (m.1 r)
  rwa [sum_exponents_eq_degree] at this

theorem rowForm_eq_X_of_single {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    ratio_scalar_descends g r = X i := by
  rw [ratio_scalar_descends, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem prod_X_pow_eq_monomial3 (m : WittMultiIndex n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (to_exp_poly m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem homogeneous_substitution_matrix_one : homogeneousSubstitutionMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, ratio_scalar_descends (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    rowForm_eq_X_of_single (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [symPow_apply_eq_coeff, mapVector, this, prod_X_pow_eq_monomial3, coeff_monomial, Matrix.one_apply,
      toFinsupp_injective2.eq_iff, eq_comm]

theorem aeval_rowForm_eq_mul (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (ratio_scalar_descends γ)
    (ratio_scalar_descends g r) = ratio_scalar_descends (g * γ) r := by
  simp only [ratio_scalar_descends, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem homogeneous_substitution_matrix_mul (g γ : Matrix (Fin 3) (Fin 3) K) : homogeneousSubstitutionMatrix (g * γ) n =
    homogeneousSubstitutionMatrix γ n * homogeneousSubstitutionMatrix g n := by
  ext m m'
  have e : mapVector (g * γ) m'.1 = aeval (ratio_scalar_descends γ) (mapVector g m'.1) := by simp only [mapVector,
      map_prod, map_pow, aeval_rowForm_eq_mul]
  rw [symPow_apply_eq_coeff, e, eq_sum_monomial_of_homogeneous (rowFormProduct_homogeneous2 g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : WittMultiIndex n) : WittMultiIndex (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, sum_exponents_eq_degree])

theorem up_apply (i : Fin 3) (m : WittMultiIndex n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_injective (i : Fin 3) : Function.Injective (up i : WittMultiIndex n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem exists_up_of_ne_zero {i : Fin 3} {m : WittMultiIndex (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := sum_exponents_eq_degree m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [up_apply]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem symPow_up_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : WittMultiIndex n) :
    homogeneousSubstitutionMatrix g (n + 1) (up i m) (up r m') = homogeneousSubstitutionMatrix g n m m' := by
  have e₁ : mapVector g (up r m').1 = X i * mapVector g m'.1 := by
    simp only [mapVector, up_apply, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, rowForm_eq_X_of_single h, mul_comm]
  have e₂ : to_exp_poly (up i m) = Finsupp.single i 1 + to_exp_poly m := Finsupp.ext fun k => by
    simp [up_apply, Finsupp.single_apply, eq_comm, add_comm]
  rw [symPow_apply_eq_coeff, symPow_apply_eq_coeff, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem symPow_action_up_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : WittMultiIndex (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : act2 W (homogeneousSubstitutionMatrix g (n + 1)) y ∘ up i =
        act2 W (homogeneousSubstitutionMatrix g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, arithmeticAction_apply, arithmeticAction_apply]
  refine (Fintype.sum_of_injective (up r) (up_injective r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (exists_up_of_ne_zero h)), smul_zero]
  · rw [symPow_up_of_single_row h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : WittMultiIndex n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_zero : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_one : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_two : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem ext_of_permuted_zero_two (σ : Equiv.Perm (Fin 3)) {m m' : WittMultiIndex n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := sum_permuted_exponents σ m
  have := sum_permuted_exponents σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← slice_zero σ hd r, h, slice_zero])

theorem exists_slice_of_third_eq (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : WittMultiIndex n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := sum_permuted_exponents σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, ext_of_permuted_zero_two σ (slice_zero ..) (by rw [slice_two, h])⟩

open Polynomial in
def dehomogenizePermuted (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem coeff_dehomogenizePermuted (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : WittMultiIndex n) :
    ((dehomogenizePermuted K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (to_exp_poly m) := by
  have e : ∀ (a : WittMultiIndex n) (c : K), dehomogenizePermuted K τ (monomial (to_exp_poly a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [dehomogenizePermuted, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [eq_sum_monomial_of_homogeneous hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (ext_of_permuted_zero_two τ h₀ h₂)]
    · rfl

def IsPermutedBlock (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem IsPermutedBlock.dehomogenize_rowFormProduct (hg : IsPermutedBlock g σ τ h) (a : Fin 3 →
    ℕ) : dehomogenizePermuted K τ (mapVector g a) =
    Polynomial.monomial (a (σ 2)) (linearForm h 0 ^ a (σ 0) * linearForm h 1 ^ a (σ 1)) := by
  have e : ∀ r, dehomogenizePermuted K τ (ratio_scalar_descends g (σ r)) = ![Polynomial.C (linearForm h 0),
      Polynomial.C (linearForm h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [ratio_scalar_descends, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [dehomogenizePermuted, linearForm]
  rw [mapVector, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem IsPermutedBlock.symPow_action_slice (hg : IsPermutedBlock g σ τ h) {d : ℕ} (hd : d ≤ n) (y : WittMultiIndex n → W) :
    act2 W (homogeneousSubstitutionMatrix g n) y ∘ slice τ hd = act2 W (symPowMatrix h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', homogeneousSubstitutionMatrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (linearForm h 0 ^ m'.1 (σ 0) * linearForm h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [symPow_apply_eq_coeff, ← coeff_dehomogenizePermuted τ (rowFormProduct_homogeneous2 g m'),
        hg.dehomogenize_rowFormProduct, slice_zero, slice_two,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, arithmeticAction_apply, arithmeticAction_apply]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (exists_slice_of_third_eq σ hd h), zero_smul]
  · rw [e, ite_eq_left (slice_two ..), slice_zero, slice_one]
    rfl

end GradedReduction
end AuxiliaryTheory.PrimeCoordinates
