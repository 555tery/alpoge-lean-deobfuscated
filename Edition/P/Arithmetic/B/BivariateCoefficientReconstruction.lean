/- Reading edition
Proves reconstruction and base change formulas for bounded-degree bivariate polynomials,
derives independence from coefficient duality, and expands polynomials in rectangular
monomial families.
-/

module
public import P.Arithmetic.B.BivariateCurveDerivationRules

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S]

private theorem coeff_sum_bivariate_monomials {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def bivariateIndexOfLe {d i j : ℕ} (h : i + j ≤ d) : BivariateCoeffIndex d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem coeff_bivariate_of_coeffs {d : ℕ} (A : BivariateCoeffIndex d → R) (i j : ℕ) :
    ((bivariateOfCoeffs2 A).coeff j).coeff i = if h : i + j ≤ d then A (bivariateIndexOfLe h) else 0 := by
  have := coeff_sum_bivariate_monomials Finset.univ (fun q : BivariateCoeffIndex d => (q.1.1.val, q.1.2.val)) A i j
  rw [bivariateOfCoeffs2, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (bivariateIndexOfLe h)]
    · simp [bivariateIndexOfLe]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem bivariate_coeff_of_coeffs {d : ℕ} (A : BivariateCoeffIndex d → R) : bivariateCoeff3 d (bivariateOfCoeffs2 A) = A := by
  funext q
  rw [bivariateCoeff3, coeff_bivariate_of_coeffs, dite_eq_left q.2]
  rfl

theorem coeff_eq_zero_of_total_degree_lt {d : ℕ} (A : BivariateCoeffIndex d → R) {i j : ℕ} (h : d < i + j) :
    ((bivariateOfCoeffs2 A).coeff j).coeff i = 0 := by
  rw [coeff_bivariate_of_coeffs, dite_eq_right (by omega)]

theorem bivariate_of_coeffs_reconstruct {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    bivariateOfCoeffs2 (bivariateCoeff3 d u) = u := by
  ext j i
  rw [coeff_bivariate_of_coeffs]
  split_ifs with h
  · rfl
  · by_contra hNonzero
    exact h (hu i j (Ne.symm hNonzero))

theorem bivariate_of_coeffs_map (f : R →+* S) {d : ℕ} (A : BivariateCoeffIndex d → R) :
    bivariateOfCoeffs2 (fun q => f (A q)) = (bivariateOfCoeffs2 A).map (mapRingHom f) := by
  simp only [bivariateOfCoeffs2, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem bivariate_of_coeffs_eq_sum_smul {d : ℕ} (A : BivariateCoeffIndex d → R) :
    bivariateOfCoeffs2 A = ∑ q : BivariateCoeffIndex d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [bivariateOfCoeffs2, smul_monomial, smul_eq_mul, mul_one]

theorem bivariate_coeff_map (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : BivariateCoeffIndex d) :
    bivariateCoeff3 d (u.map (mapRingHom f)) q = f (bivariateCoeff3 d u q) := by
  simp only [bivariateCoeff3, coeff_map, coe_mapRingHom]

private theorem degree_truncated_bivariate_lt {n : ℕ} (A : BivariateCoeffIndex n → R) :
    (bivariateOfCoeffs2 fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [coeff_bivariate_of_coeffs, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [bivariateIndexOfLe]; omega)
  · rfl
  · rfl

theorem monic_bivariate_of_coeffs_monic {n : ℕ} (A : BivariateCoeffIndex n → R) : (monicBivariateOfCoeffs A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact degree_truncated_bivariate_lt A

theorem nat_degree_monic_bivariate_of_coeffs [Nontrivial R] {n : ℕ} (A : BivariateCoeffIndex n → R) :
    (monicBivariateOfCoeffs A).natDegree = n := by
  rw [monicBivariateOfCoeffs, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_truncated_bivariate_lt A

theorem monic_coeff_zero_above_total_degree {n : ℕ} (A : BivariateCoeffIndex n → R) {i j : ℕ} (h : n < i + j) :
    ((monicBivariateOfCoeffs A).coeff j).coeff i = 0 := by
  rw [monicBivariateOfCoeffs, coeff_add, coeff_add, coeff_eq_zero_of_total_degree_lt _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem monic_bivariate_of_coeffs_map (f : R →+* S) {n : ℕ} (A : BivariateCoeffIndex n → R) :
    monicBivariateOfCoeffs (fun q => f (A q)) = (monicBivariateOfCoeffs A).map (mapRingHom f) := by
  rw [monicBivariateOfCoeffs, monicBivariateOfCoeffs, Polynomial.map_add, Polynomial.map_pow, map_X, ← bivariate_of_coeffs_map]
  congr 2
  funext q
  split_ifs <;> simp

theorem monic_bivariate_reconstruct {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : monicBivariateOfCoeffs (bivariateCoeff3 n G) = G := by
  ext j i
  rw [monicBivariateOfCoeffs, coeff_add, coeff_add, coeff_bivariate_of_coeffs, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [bivariateIndexOfLe])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [bivariateIndexOfLe]; omega) h'
    · by_contra hNonzero
      exact h (hG i j (Ne.symm hNonzero))

theorem IsCoefficientDual.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → BivariateCoeffIndex d → R} {v : α → R[X][Y]}
    (h : IsCoefficientDual L v) (f : R →+* S) : IsCoefficientDual (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [bivariate_coeff_map, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem bivariate_coeff_sum_smul {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : BivariateCoeffIndex d) : bivariateCoeff3 d (∑ a, c a • v a) q = ∑ a, c a * bivariateCoeff3 d (v a) q := by
  simp only [bivariateCoeff3, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem IsCoefficientDual.eq_zero3 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → BivariateCoeffIndex d → R}
    {v : α → R[X][Y]} (h : IsCoefficientDual L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * bivariateCoeff3 d (∑ b, c b • v b) q = c a := by
    simp only [bivariate_coeff_sum_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [bivariateCoeff3]

theorem IsCoefficientDual.coeff_eq_zero_of_dvd_sum_smul {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → BivariateCoeffIndex d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : IsCoefficientDual L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.eq_zero3 ?_
  have hCongr3 : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, hCongr3]

theorem exists_rectangular_monomial_expansion {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • bivariateMonomial R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [bivariateMonomial, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [coeff_sum_bivariate_monomials Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
