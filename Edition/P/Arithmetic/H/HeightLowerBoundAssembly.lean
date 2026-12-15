/- Reading edition
Combines exponent counting, spanning by monomial multiples, adjugate representations and
height estimates to prove m·h(x) ≤ h(f(x)) + C·(coefficient height + degree) for
homogeneous systems without common zeros.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open NumberField Height MvPolynomial Module

namespace HeightLowerBoundAssembly

variable {F : Type} [Field F]

theorem single_mem_degreeExponents (hM : DegreeExponentCount) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ degreeExponents3 q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem eval_family_ne_zero_of_no_common_zero {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem monomial_eval_ne_zero (hM : DegreeExponentCount) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : degreeExponents3 q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, single_mem_degreeExponents hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem coeff_monomial_mul_cases {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem coeff_X_pow_eq_single (hM : DegreeExponentCount) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : degreeExponents3 q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, single_mem_degreeExponents hM k D⟩ : degreeExponents3 q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, single_mem_degreeExponents hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem le_macaulayDegree_and_two_le {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ nullstellensatzDegreeBound q m ∧
    2 ≤ nullstellensatzDegreeBound q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold nullstellensatzDegreeBound
  omega

theorem height_error_le_factor_mul_add {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (nullstellensatzDegreeBound q m +
    1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ homogeneousHeightErrorFactor q m * (c + d) := by
  set N := nullstellensatzDegreeBound q m + 1
  have hN : 3 ≤ N := by have := (le_macaulayDegree_and_two_le hq hm).2; omega
  have hPowBound8 : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ homogeneousHeightErrorFactor q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ homogeneousHeightErrorFactor q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have hGrowth : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul hGrowth hsq
      _ = homogeneousHeightErrorFactor q m := by
        unfold homogeneousHeightErrorFactor
        rw [← pow_add]
        congr 1
        omega
  have hlog : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have hSqBound : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have hFirst : ((R - 1 : ℕ) : ℝ) ≤ homogeneousHeightErrorFactor q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ homogeneousHeightErrorFactor q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right hFirst hc, mul_le_mul_of_nonneg_left hlog hd,
    mul_le_mul_of_nonneg_left h2' hd]

end HeightLowerBoundAssembly

open HeightLowerBoundAssembly in
theorem height_lower_bound_assembled : HeightLowerBoundAssembly := by
  intro hN hM hSpan4 exists_selection_matrix eval_homogeneous_eq hAdjoin4 hMono q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ coeffHeight2 f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + homogeneousHeightErrorFactor q m * (coeffHeight2 f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨hMul1, -⟩ := le_macaulayDegree_and_two_le hq hm
  set E := nullstellensatzDegreeBound q m
  set R := (degreeExponents3 q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : degreeExponents3 q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel hMul1] using h1.mul (hf b.2)
  obtain ⟨selectionMatrix, hDetAux4⟩ := exists_selection_matrix F q E _ e he (hSpan4 hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : degreeExponents3 q E => (e (selectionMatrix μ)).coeff ν
  let w : degreeExponents3 q E → F := fun μ => eval x (e (selectionMatrix μ))
  let A : Fin q × degreeExponents3 q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, single_mem_degreeExponents hM p.1 E⟩ p.2
  have auxiliaryBlockCompatibility : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (eval_homogeneous_eq F q E _ e selectionMatrix he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, coeff_X_pow_eq_single hM k E, Matrix.single_one_vecMul]
    rfl
  have hLin2 : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ hDetAux4, auxiliaryBlockCompatibility, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * coeffHeight2 f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : degreeExponents3 q E × degreeExponents3 q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × degreeExponents3 q E => ((⟨Finsupp.single p.1 E, single_mem_degreeExponents hM p.1 E⟩ :
        degreeExponents3 q E), p.2)) (fun p : degreeExponents3 q E × degreeExponents3 q E => M.adjugate p.1 p.2)
    have h2 := hAdjoin4 F (degreeExponents3 q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => coeff_monomial_mul_cases f (selectionMatrix μ).1.1 (selectionMatrix μ).2 ν.1) hDetAux4
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : degreeExponents3 q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : degreeExponents3 q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ selectionMatrix :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (monomial_eval_ne_zero hM hx) (eval_family_ne_zero_of_no_common_zero f hz hx)] at h1
    linarith [hMono F q (E - m) x]
  have hconst := height_error_le_factor_mul_add hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub hMul1] at hw
  nlinarith

end ArithmeticCore.WeightedCopyFamily.MapsToProj
