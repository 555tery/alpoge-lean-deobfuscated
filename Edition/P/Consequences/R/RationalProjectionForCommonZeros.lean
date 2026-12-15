/- Reading edition
Applies a rational linear functional coefficientwise to preserve rational zeros and degree
bounds, yielding a bound for common zeros over characteristic zero fields.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Arithmetic.C.CommonZerosOfCoprimeCurvesBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial

namespace CommonZeroBound

variable {k : Type} [Field k] [CharZero k]

theorem coeff_sum_monomial_of_eventually_zero {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def projectCoefficients2 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem coeff_projectCoefficients (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (projectCoefficients2 φ p).coeff j = φ (p.coeff j) :=
  coeff_sum_monomial_of_eventually_zero _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def projectBivariate (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (projectCoefficients2 φ (H.coeff i))

theorem coeff_coeff_projectBivariate (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((projectBivariate φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [projectBivariate, coeff_sum_monomial_of_eventually_zero, coeff_projectCoefficients]
  intro i hi
  ext j
  rw [coeff_projectCoefficients, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem evalEval_eq_double_sum {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem natDegree_projectBivariate_le (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (projectBivariate φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [coeff_coeff_projectBivariate, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem natDegree_projectBivariate_coeff_le (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((projectBivariate φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_coeff_projectBivariate, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem evalEval_projectBivariate (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (projectBivariate φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [evalEval_eq_double_sum H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    evalEval_eq_double_sum (projectBivariate φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (natDegree_projectBivariate_le φ H))
      (fun i => Nat.lt_succ_of_le ((natDegree_projectBivariate_coeff_le φ H i).trans (hn i)))]
  simp only [map_sum, coeff_coeff_projectBivariate]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem total_degree_le_twice_bidegree {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    ArithmeticCore.IntegralPointCounting2.SaturatedFiltration.totalDegreeLe Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end CommonZeroBound

open CommonZeroBound in
theorem common_zero_bound : CommonZeroBound := by
  intro k _ _ n P H _ hP hPrimePowLe hH hProductAux5 hH2
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := projectBivariate φ H with hGEq2
  have hGNonneg : G ≠ 0 := fun h => hφ (by rw [← coeff_coeff_projectBivariate, ← hGEq2, h]; simp)
  have hDegreeEq : G.natDegree ≤ H.natDegree := natDegree_projectBivariate_le φ H
  have hGAux : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (natDegree_projectBivariate_coeff_le φ H i).trans (hH2 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hGNonneg
    omega
  have key := ArithmeticCore.IntegralPointCounting2.SaturatedFiltration.common_zero_bound_holds (2 *
      n) P G hP hdvd (total_degree_le_twice_bidegree hPrimePowLe.1 hPrimePowLe.2)
    (total_degree_le_twice_bidegree (by have := hPrimePowLe.1; omega) hGAux)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨hLt, hz2⟩, rfl⟩
    refine ⟨hLt, ?_⟩
    simp only [f, hGEq2, evalEval_projectBivariate φ H hH2, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end ArithmeticResults.IntegralPointCounting
