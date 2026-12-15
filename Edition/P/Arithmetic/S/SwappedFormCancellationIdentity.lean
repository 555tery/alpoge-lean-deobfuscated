/- Reading edition
Constructs explicit degree-bounded polynomials expressing a power of a constant times a
coordinate power as a combination of a renamed homogeneous form, a coordinate power, and a
linear relation polynomial.
-/

module

public import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership

public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (X_pow_mul_mem_ideal_sup)

namespace boundedMonomialDecomposition

variable {K : Type} [Field K] {d r : ℕ}

theorem total_degree_le_of_is_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem total_degree_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem total_degree_nat_cast3 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def reversedCopyIndices (r : ℕ) (i : Fin d) : Fin 2 → Constraint r × Fin d := ![(Constraint.numeratorVar, i), (Constraint.denominatorVar, i)]

def hFrameCancel (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem swap_binary_variables_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : hFrameCancel h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem swap_binary_variables_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (hFrameCancel h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem rename_swap_eq_polynomial_copy (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (reversedCopyIndices r i) (hFrameCancel (h i)) = evalCopyForm K d r h i := by
  have e : (rename (reversedCopyIndices r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (Constraint.denominatorVar, i), X (Constraint.numeratorVar, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [reversedCopyIndices]
  exact DFunLike.congr_fun e (h i)

def copyBilinearForm (r : ℕ) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) * X (Constraint.denominatorVar, i) + X (Constraint.bezoutSecond, i) * X (Constraint.numeratorVar, i)

def binomialCoefficientMonomial (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) * (G.choose k : MvPolynomial (Constraint r × Fin d) K)

def linearFormGeometricSum (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (Constraint r × Fin d) K :=
  ∑ j ∈ Finset.range G, copyBilinearForm r i ^ j * C c ^ (G - 1 - j)

theorem linear_form_total_degree_le_two (i : Fin d) :
    (copyBilinearForm (K := K) r i).totalDegree ≤ 2 := by
  unfold copyBilinearForm
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem binomial_monomial_total_degree_le (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (binomialCoefficientMonomial (K := K) r i G k).totalDegree ≤ G := by
  unfold binomialCoefficientMonomial
  have h1 := totalDegree_mul (X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) :
    MvPolynomial (Constraint r × Fin d) K) (G.choose k : MvPolynomial (Constraint r × Fin d) K)
  have h2 := totalDegree_mul (X (Constraint.bezoutFirst, i) ^ k : MvPolynomial (Constraint r × Fin d) K)
    (X (Constraint.bezoutSecond, i) ^ (G - k))
  rw [total_degree_nat_cast3] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem linear_geometric_sum_degree_le (i : Fin d) (c : K) (G : ℕ) :
    (linearFormGeometricSum r i c G).totalDegree ≤ 2 * G := by
  refine total_degree_sum_le _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (copyBilinearForm (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (copyBilinearForm (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (linear_form_total_degree_le_two (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (Constraint r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem exists_linear_power_decomposition (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Constraint r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      evalCopyForm K d r h i * Q₁ + X (Constraint.denominatorVar, i) ^ G * Q₂ =
        X (Constraint.denominatorVar, i) ^ δ * copyBilinearForm r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = hFrameCancel (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := X_pow_mul_mem_ideal_sup (swap_binary_variables_ne_zero h0) (swap_binary_variables_homogeneous hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomialCoefficientMonomial r i G k * rename (reversedCopyIndices r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomialCoefficientMonomial r i G k * rename (reversedCopyIndices r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_monomial_total_degree_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_is_homogeneous (h₁ k)))).trans (by omega))
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_monomial_total_degree_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_is_homogeneous (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, copyBilinearForm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hRenameEq := congrArg (rename (reversedCopyIndices r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hAssignZero : reversedCopyIndices r i 0 = (Constraint.numeratorVar, i) := rfl
    have f1 : reversedCopyIndices r i 1 = (Constraint.denominatorVar, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, rename_swap_eq_polynomial_copy, hAssignZero, f1] at hRenameEq
    unfold binomialCoefficientMonomial
    simp only [mul_pow]
    linear_combination (-(X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) *
      (G.choose k : MvPolynomial (Constraint r × Fin d) K))) * hRenameEq

end boundedMonomialDecomposition

open boundedMonomialDecomposition in
theorem bounded_monomial_decomposition : boundedMonomialDecomposition := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_linear_power_decomposition (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (Constraint.denominatorVar, i) ^ δ i * linearFormGeometricSum r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (Constraint.denominatorVar, i) ^ δ i : MvPolynomial (Constraint r × Fin d) K)
      (linearFormGeometricSum r i c G)
    have := linear_geometric_sum_degree_le (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : linearFormGeometricSum r i c G * (copyBilinearForm r i - C c) = copyBilinearForm r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : copiedBezoutRelation K d r c i = copyBilinearForm r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (Constraint r × Fin d) K) * hsum + X (Constraint.denominatorVar, i) ^ δ i * hg

end ArithmeticCore.Gadget.MonicPolynomialData
