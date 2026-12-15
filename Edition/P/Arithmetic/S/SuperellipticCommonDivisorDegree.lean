/- Reading edition
Shows that any common divisor of the superelliptic polynomial with its derivative and a
directional derivative has total degree zero, using homogenization, squarefreeness and a
nonvanishing evaluation.
-/

import P.Arithmetic.P.PureRootCoverPolynomial
import P.Arithmetic.B.BinaryFormsAndSylvesterRank

namespace ArithmeticCore.ControlledApproximation
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem coeff_coord_weight2 (i : Fin 2) (G : (BinaryPolynomial F)[X]) (k : ℕ) :
    (coefficientPartialDerivative i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [coefficientPartialDerivative, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem coord_weight_superelliptic_polynomial (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    coefficientPartialDerivative i (superellipticPolynomial f n N) = C (-MvPolynomial.pderiv i (swappedHomogenize f n)) := by
  ext k : 1
  rw [coeff_coord_weight2, superellipticPolynomial, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases hkEq4 : k = N <;> simp [hk, hkEq4, show N ≠ 0 by omega]

private theorem dehomogenize_pderiv_one (P : BinaryPolynomial F) :
    dehomogenize (MvPolynomial.pderiv 1 P) = derivative (dehomogenize P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [dehomogenize, MvPolynomial.pderiv_X]

private theorem dehomogenize_swapped_homogenize {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    dehomogenize (swappedHomogenize f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [swappedHomogenize, dehomogenize, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) = ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem swapped_homogenize_eq_X_pow_mul {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    swappedHomogenize f n = MvPolynomial.X 0 ^ (n - f.natDegree) * swappedHomogenize f f.natDegree := by
  refine dehomogenize_injective_of_hom (swapped_homogenize_is_homogeneous f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (swapped_homogenize_is_homogeneous f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, dehomogenize_swapped_homogenize hn, dehomogenize_swapped_homogenize le_rfl]
    simp [dehomogenize]

private theorem eval_zero_one_swapped_homogenize_ne_zero {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (swappedHomogenize f f.natDegree) ≠ 0 := by
  rw [eval_zero_one_eq_dehom_coeff (swapped_homogenize_is_homogeneous f _), dehomogenize_swapped_homogenize le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem is_unit_of_ne_zero_of_total_degree_eq_zero {p : BinaryPolynomial F} (hp : p ≠ 0) (h : p.totalDegree = 0) : IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem no_common_prime_dvd_form_and_directional [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : BinaryPolynomial F} (hπ : Prime π)
    (hg : π ∣ swappedHomogenize f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (swappedHomogenize f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (swappedHomogenize f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have hfNeZero2 : f ≠ 0 := hf.ne_zero
  have hDehomogenize : dehomogenize (swappedHomogenize f n) = f := dehomogenize_swapped_homogenize hdn
  have hEulerIdentity := congrArg dehomogenize (swapped_homogenize_is_homogeneous f n).sum_X_mul_pderiv
  have hDehomXZero : dehomogenize (MvPolynomial.X 0 : BinaryPolynomial F) = 1 := by simp [dehomogenize]
  have hX1 : dehomogenize (MvPolynomial.X 1 : BinaryPolynomial F) = Polynomial.X := by simp [dehomogenize]
  have hDehomConst : dehomogenize (MvPolynomial.C β : BinaryPolynomial F) = Polynomial.C β := by simp [dehomogenize]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, dehomogenize_pderiv_one, hDehomogenize, hDehomXZero, hX1,
    one_mul] at hEulerIdentity
  have hPowerIdentity : dehomogenize (MvPolynomial.pderiv 0 (swappedHomogenize f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (swappedHomogenize f n)) = n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, dehomogenize_pderiv_one, hDehomogenize, hDehomConst, ← hEulerIdentity]
    ring
  have hunit : IsUnit (dehomogenize π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have hCoprimeConstSubX : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : dehomogenize π ∣ f := hDehomogenize ▸ map_dvd dehomogenize hg
    have h2 : dehomogenize π ∣ n • f + (C β - X) * derivative f := hPowerIdentity ▸ map_dvd dehomogenize hw
    have h3 : dehomogenize π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (hCoprimeConstSubX.mul_right hsep).isUnit_of_dvd' h1 h3
  have hPiNeZero : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (swappedHomogenize f f.natDegree) ≠ 0 := eval_zero_one_swapped_homogenize_ne_zero hfNeZero2
  have hsplit : swappedHomogenize f n = MvPolynomial.X 0 ^ (n - f.natDegree) * swappedHomogenize f f.natDegree :=
    swapped_homogenize_eq_X_pow_mul hdn
  have hXZeroDvdPi : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have hQNeZero : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain hPiNeZero hQNeZero, MvPolynomial.totalDegree_X] at htd
      have hPiDegreeNeZero : π.totalDegree ≠ 0 := fun h0 => hπ.not_isUnit (is_unit_of_ne_zero_of_total_degree_eq_zero hPiNeZero h0)
      have hQUnit : IsUnit q := is_unit_of_ne_zero_of_total_degree_eq_zero hQNeZero (by omega)
      exact hQUnit.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := dehomogenize_degree_of_dvd (swapped_homogenize_is_homogeneous f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (is_unit_of_ne_zero_of_total_degree_eq_zero hPiNeZero (by omega))
  have heval : ∀ P : BinaryPolynomial F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (hXZeroDvdPi.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (hXZeroDvdPi.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem total_degree_common_companion_dvd_eq_zero {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {h : BinaryPolynomial F}
    (h1 : h ∣ normInAdjoinRoot (superellipticPolynomial f n N) (derivative (superellipticPolynomial f n N)))
    (h2 : h ∣ normInAdjoinRoot (superellipticPolynomial f n N) (weightedDirectionalDerivative
        (superellipticPolynomial f n N) 1 β 0)) : h.totalDegree = 0 := by
  have hMonic : (superellipticPolynomial f n N).Monic := superelliptic_polynomial_monic f n hN
  have hdim : (AdjoinRoot.powerBasis' hMonic).dim = N := nat_degree_superelliptic_polynomial f n N
  have hnorm : ∀ u : BinaryPolynomial F, Algebra.norm (BinaryPolynomial F) (AdjoinRoot.of (superellipticPolynomial f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' hMonic).basis,
      Fintype.card_fin, hdim]
  have hRootPow : AdjoinRoot.root (superellipticPolynomial f n N) ^ N = AdjoinRoot.of (superellipticPolynomial f n N)
      (swappedHomogenize f n) := by
    have h0 : AdjoinRoot.mk (superellipticPolynomial f n N) (X ^ N - C (swappedHomogenize f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (BinaryPolynomial F) (AdjoinRoot.root (superellipticPolynomial f n N)) ^ N = swappedHomogenize f n ^ N := by
    rw [← map_pow, hRootPow, hnorm]
  have hDerivative : derivative (superellipticPolynomial f n N) = C (N : BinaryPolynomial F) * X ^ (N - 1) := by
    simp [superellipticPolynomial, derivative_X_pow]
  have hDerivativeCompanion : normInAdjoinRoot (superellipticPolynomial f n N) (derivative (superellipticPolynomial f n N)) =
      (N : BinaryPolynomial F) ^ N * Algebra.norm (BinaryPolynomial F) (AdjoinRoot.root (superellipticPolynomial f n N)) ^ (N - 1) := by
    rw [normInAdjoinRoot, hDerivative, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have hDirectionalDerivative : weightedDirectionalDerivative (superellipticPolynomial f n N) 1 β 0 =
      C (-(MvPolynomial.pderiv 0 (swappedHomogenize f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (swappedHomogenize f n))) := by
    rw [weightedDirectionalDerivative, coord_weight_superelliptic_polynomial f n hN, coord_weight_superelliptic_polynomial f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
    congr 1
    ring
  have hCLower : normInAdjoinRoot (superellipticPolynomial f n N) (weightedDirectionalDerivative
      (superellipticPolynomial f n N) 1 β 0) = (-(MvPolynomial.pderiv 0 (swappedHomogenize f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (swappedHomogenize f n))) ^ N := by
    rw [normInAdjoinRoot, hDirectionalDerivative, AdjoinRoot.mk_C, hnorm]
  rw [hDerivativeCompanion] at h1
  rw [hCLower] at h2
  have hfNeZero2 : f ≠ 0 := hf.ne_zero
  have hg0 : swappedHomogenize f n ≠ 0 := swapped_homogenize_ne_zero hfNeZero2 (by omega)
  have hr0 : Algebra.norm (BinaryPolynomial F) (AdjoinRoot.root (superellipticPolynomial f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have hNPowUnit : IsUnit ((N : BinaryPolynomial F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hNPowUnit.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain hHNeZero hBNeZero, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, hPiDvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hHNeZero
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have hPiDvdNorm : π ∣ Algebra.norm (BinaryPolynomial F) (AdjoinRoot.root (superellipticPolynomial f n N)) := by
    rcases hπ.dvd_or_dvd (hPiDvd.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h hNPowUnit) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have hPiDvdHomogenization : π ∣ swappedHomogenize f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow hPiDvdNorm (by omega)
  have hPiDvdOfNegPow := dvd_neg.mp (hπ.dvd_of_dvd_pow (hPiDvd.trans h2))
  exact no_common_prime_dvd_form_and_directional hf hn hβ hπ hPiDvdHomogenization hPiDvdOfNegPow

end ArithmeticCore.ControlledApproximation
