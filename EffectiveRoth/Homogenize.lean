import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import EffectiveRoth.Basic

/-!
# Homogenization of univariate integer polynomials

Reading edition of project 11, `P.M40701` (lines 10–325).
Homogenizes a univariate polynomial `f : Polynomial ℤ` into a binary form of degree `d`,
showing that evaluation, degree, `ℓ¹`-norm, and squarefreeness are preserved, and deriving
nonvanishing and root/Lipschitz bounds needed for rational approximation.
-/

namespace EffectiveRothReading

open MvPolynomial

-- Project 11 · P.M40701 · lines 10–14
/-- Homogenization of `f : Polynomial ℤ` to a binary form of degree `d`. -/
noncomputable def homogenize (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

/-- Equivalence viewing a bivariate rational polynomial as a univariate polynomial over `ℚ[X₀]`. -/
noncomputable def binaryPolyEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

-- Project 11 · P.M40701 · lines 26–29
theorem eval_homogenize (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalForm (homogenize d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [evalForm, homogenize, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one]

-- Project 11 · P.M40701 · lines 30–46
theorem cast_eval_homogenize {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d) (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((evalForm (homogenize d f) x y : ℤ) : K) =
      (y : K) ^ d * (f.map (Int.castRingHom K)).eval ((x : K) / y) := by
  rw [eval_homogenize, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have hySplit : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hid]
  rw [hySplit, div_pow]
  simp only [eq_intCast]
  field_simp

-- Project 11 · P.M40701 · lines 47–56
theorem homogenize_eq_sum_monomials (d : ℕ) (f : Polynomial ℤ) :
    homogenize d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold homogenize
  apply Finset.sum_congr rfl
  intro i _
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

-- Project 11 · P.M40701 · lines 57–74
theorem coeff_homogenize (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (homogenize d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [homogenize_eq_sum_monomials, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    split_ifs with h
    · exfalso
      apply hik
      have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
      simpa using this
    · rfl
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

-- Project 11 · P.M40701 · lines 75–99
/-- Homogenizing a univariate polynomial preserves its coefficient `ℓ¹`-norm. -/
theorem formNorm_homogenize (d : ℕ) (f : Polynomial ℤ) :
    formNorm (homogenize d f) = polyNorm f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (homogenize d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, homogenize_eq_sum_monomials, coeff_sum] at hm
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hne
    split_ifs at hne with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hne
  unfold formNorm polyNorm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_homogenize]

-- Project 11 · P.M40701 · lines 100–110
theorem isHomogeneous_homogenize {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (homogenize d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hid : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

-- Project 11 · P.M40701 · lines 111–115
theorem map_homogenize (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (homogenize d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [homogenize, map_sum]

-- Project 11 · P.M40701 · lines 116–131
theorem binaryPolyEquiv_monomial (a : ℚ) (i j : ℕ) :
    binaryPolyEquiv (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : binaryPolyEquiv (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : binaryPolyEquiv (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : binaryPolyEquiv (C a) = Polynomial.C (C a) := by
    have h := binaryPolyEquiv.commutes a
    rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
    exact h
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

-- Project 11 · P.M40701 · lines 132–208
/-- Homogenizing a polynomial that is irreducible over `ℚ` yields a squarefree binary form. -/
theorem squarefree_homogenize {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (homogenize d f)) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPdef⟩ : ∃ P, P = binaryPolyEquiv
      (MvPolynomial.map (Int.castRingHom ℚ) (homogenize d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [hPdef, map_homogenize, map_sum]
    simp only [binaryPolyEquiv_monomial]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    exact_mod_cast this
  have hPdeg : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hPlc : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, hPdeg, hPc, Nat.sub_self, pow_zero, mul_one]
  have hPlcUnit : IsUnit P.leadingCoeff := by
    rw [hPlc]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hPeval : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hAdef⟩ : ∃ A, A = binaryPolyEquiv a := ⟨_, rfl⟩
  have hA : P = A * A * binaryPolyEquiv b := by
    rw [hPdef, hb, map_mul, map_mul, hAdef]
  have hAlcUnit : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hPlcUnit
    exact ⟨A.leadingCoeff * (binaryPolyEquiv b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(binaryPolyEquiv b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← hPeval, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hAmapDeg : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
      (hAlcUnit.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have hAdeg : A.natDegree = 0 := by
    rw [← hAmapDeg]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hAunit : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hAdeg]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, hAdeg]
    rwa [← this]
  rw [hAdef] at hAunit
  simpa using hAunit.map binaryPolyEquiv.symm

/-- Combining `isHomogeneous_homogenize` and `squarefree_homogenize`. -/
theorem isSquarefreeForm_homogenize {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    IsSquarefreeForm d (homogenize d f) :=
  ⟨isHomogeneous_homogenize hd.le, squarefree_homogenize hd hirr⟩

-- Project 11 · P.M40701 · lines 209–225
/-- The homogenization of an irreducible polynomial of degree `≥ 2` does not vanish at `(x, y)` for `y ≠ 0`. -/
theorem eval_homogenize_ne_zero {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    evalForm (homogenize d f) x y ≠ 0 := by
  intro h0
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := cast_eval_homogenize (K := ℚ) hd.le x y hyq
  rw [h0, Int.cast_zero] at h
  have hroot : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hyq)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

/-- An irreducible polynomial over `ℚ` has coefficient `ℓ¹`-norm at least `1`. -/
theorem one_le_polyNorm_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (h2 : 2 ≤ d) (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    1 ≤ polyNorm f := by
  rw [← formNorm_homogenize d f]
  apply one_le_formNorm
  intro h
  apply eval_homogenize_ne_zero hd h2 hirr 0 1 one_ne_zero
  rw [h]
  simp [evalForm]

-- Project 11 · P.M40701 · lines 226–230
theorem eval_map_eq_sum (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

-- Project 11 · P.M40701 · lines 231–277
/-- Every real root of a nonzero integer polynomial `f` satisfies `|α| ≤ polyNorm f`. -/
theorem abs_root_le_polyNorm {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (h1d : 1 ≤ d)
    (hf : f ≠ 0) (hL : 1 ≤ polyNorm f) {α : ℝ}
    (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ polyNorm f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push Not at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [eval_map_eq_sum, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have hid : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ polyNorm f := by
    unfold polyNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ polyNorm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

-- Project 11 · P.M40701 · lines 278–300
theorem abs_pow_sub_pow_le {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := abs_pow_sub_pow_le hR hu hv i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have hvi : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hv i
    have hnn : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right hnn hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)|
        ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hvi (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

-- Project 11 · P.M40701 · lines 301–325
/-- Lipschitz bound for evaluating `f` on `[-R, R]` when `1 ≤ R`. -/
theorem abs_eval_sub_eval_le {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ}
    (hR : 1 ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * polyNorm f * R ^ d * |u - v| := by
  rw [eval_map_eq_sum, eval_map_eq_sum, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hid : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := abs_pow_sub_pow_le hR hu hv i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hid) (pow_le_pow_right₀ hR hid)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * polyNorm f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold polyNorm
        ring

end EffectiveRothReading
