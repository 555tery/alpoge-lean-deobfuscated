/- Reading edition
Uses a homogeneous change of variables and a difference of powers to decompose c^δ m^G
into four terms with explicit coefficient degree bounds.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (X_pow_mul_mem_ideal_sup)

section Discriminant2
variable {K : Type} [Field K]

theorem total_degree_le_of_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem total_degree_sum_le_of_forall_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem total_degree_nat_cast {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def subtractFirstVariable (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem subtract_first_variable_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : subtractFirstVariable h ≠ 0 := by
  have hSubstitutionComp : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun hSubstitutionComp h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold subtractFirstVariable at e
  rw [e, map_zero]

theorem subtract_first_variable_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (subtractFirstVariable h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [subtractFirstVariable] using this

def copyACVariables {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → AuxVar2 r × Fin d := ![(AuxVar2.a, i), (AuxVar2.c, i)]

theorem rename_subtract_eq_polynomial_copy {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (copyACVariables r i) (subtractFirstVariable h) = polynomialCopy K d r h i := by
  have : (rename (copyACVariables r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (AuxVar2.a, i), X (AuxVar2.c, i) - X (AuxVar2.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [copyACVariables]
  exact DFunLike.congr_fun this h

end Discriminant2

section Counting2
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def substitutedLinearForm : MvPolynomial (AuxVar2 r × Fin d) K :=
  X (AuxVar2.t, i) * X (AuxVar2.a, i) + X (AuxVar2.s, i) * (X (AuxVar2.c, i) - X (AuxVar2.a, i))

def binomialWeight (G k : ℕ) : MvPolynomial (AuxVar2 r × Fin d) K :=
  X (AuxVar2.t, i) ^ k * X (AuxVar2.s, i) ^ (G - k) * (G.choose k : MvPolynomial (AuxVar2 r × Fin d) K)

def powerDifferenceSum (G : ℕ) : MvPolynomial (AuxVar2 r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (AuxVar2.m, i) ^ j * substitutedLinearForm K r i ^ (G - 1 - j)

theorem substituted_form_total_degree_le : (substitutedLinearForm K r i).totalDegree ≤ 2 := by
  unfold substitutedLinearForm
  have h1 := totalDegree_mul (X (AuxVar2.t, i) : MvPolynomial (AuxVar2 r × Fin d) K) (X (AuxVar2.a, i))
  have h2 := totalDegree_mul (X (AuxVar2.s, i) : MvPolynomial (AuxVar2 r × Fin d) K) (X (AuxVar2.c, i) - X (AuxVar2.a, i))
  have h3 := totalDegree_sub (X (AuxVar2.c, i) : MvPolynomial (AuxVar2 r × Fin d) K) (X (AuxVar2.a, i))
  have h4 := totalDegree_add (X (AuxVar2.t, i) * X (AuxVar2.a, i) : MvPolynomial (AuxVar2 r × Fin d) K)
    (X (AuxVar2.s, i) * (X (AuxVar2.c, i) - X (AuxVar2.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (AuxVar2.t, i) * X (AuxVar2.a, i) : MvPolynomial (AuxVar2 r × Fin d) K).totalDegree
      (X (AuxVar2.s, i) * (X (AuxVar2.c, i) - X (AuxVar2.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem binomial_weight_total_degree_le {G k : ℕ} (hk : k ≤ G) : (binomialWeight K r i G k).totalDegree ≤ G := by
  unfold binomialWeight
  have h1 := totalDegree_mul (X (AuxVar2.t, i) ^ k * X (AuxVar2.s, i) ^ (G - k) : MvPolynomial (AuxVar2 r × Fin d) K)
    (G.choose k : MvPolynomial (AuxVar2 r × Fin d) K)
  have h2 := totalDegree_mul (X (AuxVar2.t, i) ^ k : MvPolynomial (AuxVar2 r × Fin d) K) (X (AuxVar2.s, i) ^ (G - k))
  rw [total_degree_nat_cast] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem power_difference_term_degree_bounds (G j : ℕ) (hj : j < G) :
    (X (AuxVar2.s, i) * (X (AuxVar2.m, i) ^ j * substitutedLinearForm K r i ^ (G - 1 - j)) :
        MvPolynomial (AuxVar2 r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (AuxVar2.m, i) ^ j * substitutedLinearForm K r i ^ (G - 1 - j) : MvPolynomial (AuxVar2 r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (AuxVar2.s, i) : MvPolynomial (AuxVar2 r × Fin d) K)
    (X (AuxVar2.m, i) ^ j * substitutedLinearForm K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (AuxVar2.m, i) ^ j : MvPolynomial (AuxVar2 r × Fin d) K) (substitutedLinearForm K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (substitutedLinearForm K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (substituted_form_total_degree_le K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem power_difference_sum_degree_le (G : ℕ) : (powerDifferenceSum K r i G).totalDegree ≤ 2 * G :=
  total_degree_sum_le_of_forall_le _ _ _ fun j hj => (power_difference_term_degree_bounds K r i G j (Finset.mem_range.mp hj)).2

theorem s_mul_power_difference_sum_degree_le (G : ℕ) : (X (AuxVar2.s, i) * powerDifferenceSum K r i G).totalDegree ≤ 2 * G := by
  unfold powerDifferenceSum
  rw [Finset.mul_sum]
  exact total_degree_sum_le_of_forall_le _ _ _ fun j hj => (power_difference_term_degree_bounds K r i G j
      (Finset.mem_range.mp hj)).1.trans (by omega)

end Counting2

section PrimeIdeals
variable {K : Type} [Field K] {d r : ℕ}

theorem copied_rel_four_eq (i : Fin d) :
    indexedRelation K d r 4 i = X (AuxVar2.c, i) - (X (AuxVar2.a, i) + X (AuxVar2.b, i)) := by
  have : rel r 4 = X AuxVar2.c - (X AuxVar2.a + X AuxVar2.b) := rfl
  simp [indexedRelation, this]

theorem copied_rel_five_eq (i : Fin d) :
    indexedRelation K d r 5 i = X (AuxVar2.m, i) - (X (AuxVar2.s, i) * X (AuxVar2.b, i) + X (AuxVar2.t, i) * X (AuxVar2.a, i)) := by
  have : rel r 5 = X AuxVar2.m - (X AuxVar2.s * X AuxVar2.b + X AuxVar2.t * X AuxVar2.a) := rfl
  simp [indexedRelation, this]

theorem decompose_m_power_using_relations (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (AuxVar2 r × Fin d) K)
    (hsum : polynomialCopy K d r h i * Q₁ + X (AuxVar2.c, i) ^ G * Q₂ = X (AuxVar2.c, i) ^ δ * substitutedLinearForm K r i ^ G) :
    X (AuxVar2.c, i) ^ δ * X (AuxVar2.m, i) ^ G = polynomialCopy K d r h i * Q₁ + X (AuxVar2.c, i) ^ G * Q₂ +
      indexedRelation K d r 4 i * (-(X (AuxVar2.c, i) ^ δ * (X (AuxVar2.s, i) * powerDifferenceSum K r i G))) +
      indexedRelation K d r 5 i * (X (AuxVar2.c, i) ^ δ * powerDifferenceSum K r i G) := by
  have hg : powerDifferenceSum K r i G * (X (AuxVar2.m, i) - substitutedLinearForm K r i) = X (AuxVar2.m,
      i) ^ G - substitutedLinearForm K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [copied_rel_four_eq, copied_rel_five_eq]
  unfold substitutedLinearForm at hsum hg
  linear_combination (-1 : MvPolynomial (AuxVar2 r × Fin d) K) * hsum - X (AuxVar2.c, i) ^ δ * hg

theorem exists_bounded_form_decomposition (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (AuxVar2 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      polynomialCopy K d r h i * Q₁ + X (AuxVar2.c, i) ^ G * Q₂ = X (AuxVar2.c, i) ^ δ * substitutedLinearForm K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = subtractFirstVariable h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := X_pow_mul_mem_ideal_sup (subtract_first_variable_ne_zero h0)
          (subtract_first_variable_homogeneous hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomialWeight K r i G k * rename (copyACVariables r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomialWeight K r i G k * rename (copyACVariables r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_weight_total_degree_le K r i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₁ k)))).trans (by omega))
  · refine total_degree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_weight_total_degree_le K r i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_homogeneous (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, substitutedLinearForm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hRenamedEq := congrArg (rename (copyACVariables r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hCopyZero : copyACVariables r i 0 = (AuxVar2.a, i) := rfl
    have f1 : copyACVariables r i 1 = (AuxVar2.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, rename_subtract_eq_polynomial_copy, hCopyZero, f1] at hRenamedEq
    unfold binomialWeight
    simp only [mul_pow]
    linear_combination (-(X (AuxVar2.t, i) ^ k * X (AuxVar2.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (AuxVar2 r × Fin d) K))) * hRenamedEq

theorem exists_auxiliary_polynomials : boundedMonomialDecomposition := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_bounded_form_decomposition (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (AuxVar2.c, i) ^ δ * (X (AuxVar2.s, i) * powerDifferenceSum K r i G)), X (AuxVar2.c,
      i) ^ δ * powerDifferenceSum K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, decompose_m_power_using_relations h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (AuxVar2.c, i) ^ δ : MvPolynomial (AuxVar2 r × Fin d) K) (X (AuxVar2.s, i) * powerDifferenceSum K r i G)
    have := s_mul_power_difference_sum_degree_le K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (AuxVar2.c, i) ^ δ : MvPolynomial (AuxVar2 r × Fin d) K) (powerDifferenceSum K r i G)
    have := power_difference_sum_degree_le K r i G
    simp only [totalDegree_X_pow] at *
    omega

end PrimeIdeals

end ArithmeticCore.A
