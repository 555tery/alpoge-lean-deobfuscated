/- Reading edition
Builds the monomial basis of homogeneous polynomials of degree N, computes the dimension,
and shows the coefficient matrix after linear substitution multiplies the determinant by
that of the induced map.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements

public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial Module AmpleCotangent2.TangentHeightLowerBound

namespace HomogeneousDimDetSubst

variable {K : Type} [Field K] {q N : ℕ}

theorem to_exponent_injective3 : Function.Injective (HomogeneousExponent2.toExponent3 : HomogeneousExponent2 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [HomogeneousExponent2.toExponent3] using this

theorem degree_to_exponent2 (μ : HomogeneousExponent2 q N) : μ.toExponent3.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [HomogeneousExponent2.toExponent3] using μ.2

theorem exists_exponent_of_degree_eq {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : HomogeneousExponent2 q N, μ.toExponent3 = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [HomogeneousExponent2.toExponent3]

def homogeneousCoeffMap : homogeneousSubmodule (Fin q) K N →ₗ[K] HomogeneousExponent2 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.toExponent3
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem constraint_coeffs_injective : Function.Injective (homogeneousCoeffMap : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := exists_exponent_of_degree_eq hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem constraint_coeffs_surjective : Function.Surjective (homogeneousCoeffMap : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.toExponent3 (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (degree_to_exponent2 μ)
  · funext ν
    simp only [homogeneousCoeffMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [to_exponent_injective3.ne hμ]
    · simp

def homogeneousCoeffBasis : Basis (HomogeneousExponent2 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective homogeneousCoeffMap ⟨constraint_coeffs_injective, constraint_coeffs_surjective⟩)

theorem homogeneous_coeff_basis_repr (p : homogeneousSubmodule (Fin q) K N) (μ : HomogeneousExponent2 q N) :
    homogeneousCoeffBasis.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.toExponent3 := by
  simp [homogeneousCoeffBasis, homogeneousCoeffMap]

theorem coeff_matrix_eq_basis_to_matrix (v : HomogeneousExponent2 q N → homogeneousSubmodule (Fin q) K N) :
    homogeneousCoeffMatrix (fun k => (v k : MvPolynomial (Fin q) K)) = homogeneousCoeffBasis.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, homogeneous_coeff_basis_repr]
  rfl

theorem basis_to_matrix_comp_linear {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end HomogeneousDimDetSubst

open HomogeneousDimDetSubst in
theorem homogeneous_dim_and_det_subst : HomogeneousDimDetSubst := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis homogeneousCoeffBasis, fun G e he => ?_⟩
  classical
  let v : HomogeneousExponent2 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : homogeneousCoeffMatrix e = homogeneousCoeffBasis.toMatrix v := coeff_matrix_eq_basis_to_matrix v
  have h2 : (homogeneousCoeffMatrix fun k => subst G (e k)) = homogeneousCoeffBasis.toMatrix (fun k => homogeneousSubstitution5 G N (v k)) :=
    coeff_matrix_eq_basis_to_matrix (fun k => homogeneousSubstitution5 G N (v k))
  rw [h2, basis_to_matrix_comp_linear, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
