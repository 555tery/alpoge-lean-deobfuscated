/- Reading edition
Proves that a total-degree-two rational binary polynomial on a wide region is a
line-family case, a norm-form or composite case, or linear in the first variable, by
analyzing the discriminant of its quadratic part.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

namespace QuadraticCase

def monoExp (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def binaryCoeff (f : BinaryPolynomial2) (i j : ℕ) : ℚ := f.coeff (monoExp i j)

lemma monoExp_zero (i j : ℕ) : monoExp i j 0 = i := by simp [monoExp]

lemma monoExp_one (i j : ℕ) : monoExp i j 1 = j := by simp [monoExp]

lemma eq_monoExp (m : Fin 2 →₀ ℕ) : m = monoExp (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [monoExp]

lemma exponent_sum_le_two_of_mem_support {f : BinaryPolynomial2} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma eval_quadratic_expand {f : BinaryPolynomial2} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = binaryCoeff f 2 0 * x 0 ^ 2 + binaryCoeff f 1 1 * (x 0 * x 1) + binaryCoeff f 0 2 * x 1 ^ 2 +
      binaryCoeff f 1 0 * x 0 + binaryCoeff f 0 1 * x 1 + binaryCoeff f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => monoExp p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [monoExp_zero, monoExp_one] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => monoExp p.1 p.2) := by
    intro m hm
    have h := exponent_sum_le_two_of_mem_support hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (eq_monoExp m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, binaryCoeff, monoExp_zero, monoExp_one]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma degreeOf_zero_le_one_of_coeff {f : BinaryPolynomial2} (hf : f.totalDegree ≤ 2) (h : binaryCoeff f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := exponent_sum_le_two_of_mem_support hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [eq_monoExp m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def shearSwapEquiv (w : ℚ) : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma shear_transport_apply (w : ℚ) (z : ℚ × ℚ) : automorphismPointMap (shearSwapEquiv w) z = (w * z.1 + z.2, z.1) := by
  simp [automorphismPointMap, shearSwapEquiv, ev]

lemma eval_shear2 (w : ℚ) (f : BinaryPolynomial2) (x : Fin 2 → ℚ) :
    eval x (shearSwapEquiv w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (shearSwapEquiv w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma degreeOf_zero_quadratic_in_y (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : BinaryPolynomial2).degreeOf 0 = 0 := by
  have hX : (X 1 : BinaryPolynomial2).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma degreeOf_linear_in_x_le_one (p q : BinaryPolynomial2) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma lineFamily_of_rational_root {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS :
    ContainsVerticalConeTails S) (w : ℚ)
    (hw : binaryCoeff f 2 0 * w ^ 2 + binaryCoeff f 1 1 * w + binaryCoeff f 0 2 = 0) : HasLinearRayFamily f S := by
  refine ⟨shearSwapEquiv w, 0, by simp [shear_transport_apply], ?_, ?_⟩
  · have heq : shearSwapEquiv w f = X 0 * (C (2 * binaryCoeff f 2 0 * w + binaryCoeff f 1 1) * X 1 +
          C (binaryCoeff f 1 0 * w + binaryCoeff f 0 1)) +
        (C (binaryCoeff f 2 0) * X 1 ^ 2 + C (binaryCoeff f 1 0) * X 1 + C (binaryCoeff f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_shear2, eval_quadratic_expand hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply degreeOf_linear_in_x_le_one _ _ _ (degreeOf_zero_quadratic_in_y _ _ _)
    have := degreeOf_zero_quadratic_in_y 0 (2 * binaryCoeff f 2 0 * w + binaryCoeff f 1 1)
      (binaryCoeff f 1 0 * w + binaryCoeff f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [shear_transport_apply]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma normForm_of_nonsquare_disc {f : BinaryPolynomial2} (hf : f.totalDegree ≤ 2) (ha : binaryCoeff f 2 0 ≠ 0)
    (hD : ¬ IsSquare (binaryCoeff f 1 1 ^ 2 - 4 * binaryCoeff f 2 0 * binaryCoeff f 0 2)) : IsCompositeOrQuadraticNorm f := by
  set a := binaryCoeff f 2 0 with ha'
  set b := binaryCoeff f 1 1 with hb'
  set c := binaryCoeff f 0 2 with hc'
  set d := binaryCoeff f 1 0 with hd'
  set e := binaryCoeff f 0 1 with heBound2
  set g := binaryCoeff f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with hDDef
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [eval_quadratic_expand hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [hDDef, hL]
    ring

end QuadraticCase

open QuadraticCase in
theorem quadratic_case_trichotomy : QuadraticCaseTrichotomy := by
  intro f S hf hS
  by_cases ha : binaryCoeff f 2 0 = 0
  · exact Or.inr (Or.inr (degreeOf_zero_le_one_of_coeff hf ha))
  by_cases hD : IsSquare (binaryCoeff f 1 1 ^ 2 - 4 * binaryCoeff f 2 0 * binaryCoeff f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (lineFamily_of_rational_root hf hS ((r - binaryCoeff f 1 1) / (2 * binaryCoeff f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (normForm_of_nonsquare_disc hf ha hD))
end ArithmeticCore.Deduction2.BinaryValues2
