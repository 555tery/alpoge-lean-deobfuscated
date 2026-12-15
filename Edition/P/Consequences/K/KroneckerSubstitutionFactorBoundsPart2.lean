/- Reading edition
Encodes bounded multivariate exponents in base e + 1 and uses the resulting univariate
substitution to bound coefficients of factors of nonzero integer polynomials.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private def kroneckerExponent2 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def kroneckerSubstitution {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma kronecker_exponent_lt_pow {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    kroneckerExponent2 e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma kronecker_exponent_injective_on_box {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : kroneckerExponent2 e s = kroneckerExponent2 e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma exponent_le_of_mem_support {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma kronecker_substitution_monomial {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    kroneckerSubstitution e (MvPolynomial.monomial s c) = C c * X ^ kroneckerExponent2 e s := by
  have hProdBound : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ kroneckerExponent2 e s := by
    rw [kroneckerExponent2, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [kroneckerSubstitution, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hProdBound, Polynomial.algebraMap_eq]

private lemma kronecker_substitution_eq_sum {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    kroneckerSubstitution e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ kroneckerExponent2 e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => kronecker_substitution_monomial e s (P.coeff s)

private lemma coeff_kronecker_substitution {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (kroneckerSubstitution e P).coeff k =
      ∑ s ∈ P.support, if k = kroneckerExponent2 e s then P.coeff s else 0 := by
  rw [kronecker_substitution_eq_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma coeff_kronecker_at_support {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (kroneckerSubstitution e P).coeff (kroneckerExponent2 e s) = P.coeff s := by
  rw [coeff_kronecker_substitution, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht htSpec
    refine ite_eq_right_iff.2 fun h => absurd ?_ htSpec
    exact (kronecker_exponent_injective_on_box (exponent_le_of_mem_support hP hs)
      (exponent_le_of_mem_support hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma coeff_kronecker_eq_zero_of_not_hit {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, kroneckerExponent2 e s ≠ k) : (kroneckerSubstitution e P).coeff k = 0 := by
  rw [coeff_kronecker_substitution]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma abs_coeff_kronecker_le {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(kroneckerSubstitution e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, kroneckerExponent2 e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [coeff_kronecker_at_support hP hs]
    exact hH s
  · push Not at h
    rw [coeff_kronecker_eq_zero_of_not_hit h, abs_zero]
    exact Int.natCast_nonneg H

private lemma natDegree_kronecker_lt {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (kroneckerSubstitution e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (kroneckerSubstitution e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [kronecker_substitution_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (kronecker_exponent_lt_pow (exponent_le_of_mem_support hP hs)))
  omega

private lemma kronecker_ne_zero {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : kroneckerSubstitution e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := coeff_kronecker_at_support hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem multivariate_factor_size_bound : PolynomialFactorSizeBound := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨hdeg, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have hDegreeMul := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have hProdLe : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨hProdLe, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (kroneckerSubstitution e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (kroneckerSubstitution e A).map (Int.castRingHom ℂ) with hg
  set h := (kroneckerSubstitution e B).map (Int.castRingHom ℂ) with hh
  have hFactorization9 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have hLower : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (kroneckerSubstitution e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (kronecker_ne_zero hB hBe)
    have h1 : (1 : ℤ) ≤ |(kroneckerSubstitution e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have hMemA : g.coeff (kroneckerExponent2 e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, coeff_kronecker_at_support hProdLe hs, eq_intCast]
  have hgDegree : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (natDegree_kronecker_lt hProdLe)
  have hfDegree : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (natDegree_kronecker_lt hdeg)
  have hChoose2 : ((g.natDegree.choose (kroneckerExponent2 e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (kroneckerExponent2 e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hgDegree.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range hfDegree) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := abs_coeff_kronecker_le hdeg hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (kroneckerExponent2 e s)‖ := by
          rw [hMemA, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (kroneckerExponent2 e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ hLower
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← hFactorization9]
          exact mul_le_mul hChoose2 hM (mahlerMeasure_nonneg _) (by positivity)
  unfold factorHeightBound
  exact_mod_cast key

end ArithmeticResults.PolynomialSieveBounds
