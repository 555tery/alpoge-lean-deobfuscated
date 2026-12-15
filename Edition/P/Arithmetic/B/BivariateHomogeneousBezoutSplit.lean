/- Reading edition
Decomposes bivariate homogeneous polynomials into a pure second-variable leading term plus
a multiple of the first variable, proving a homogeneous representation modulo powers of a
nonvanishing form and the first variable.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly

noncomputable section
namespace ArithmeticCore.D
open MvPolynomial

variable {K : Type} [Field K]

theorem weight_one_fin_two (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem eq_single_of_zero_first {d : Fin 2 →₀ ℕ} {k : ℕ} (h0 : d 0 = 0) (hk : d 0 + d 1 = k) :
    d = Finsupp.single 1 k := by
  ext i
  fin_cases i <;> simp_all

theorem homogeneous_binary_eval {φ : MvPolynomial (Fin 2) K} {m : ℕ} (hφ : φ.IsHomogeneous m) (c : K) :
    (C c * φ).IsHomogeneous m := by
  have h := (isHomogeneous_C (Fin 2) c).mul hφ
  rwa [zero_add] at h

theorem dehomogenize_pow_eq {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    eval ![0, 1] P = P.coeff (Finsupp.single 1 k) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 1 k)]
  · simp [Finsupp.single_apply]
  · intro b hb hbCond
    have hw := hP (mem_support_iff.1 hb)
    rw [weight_one_fin_two] at hw
    have h0 : b 0 ≠ 0 := fun h0 => hbCond (eq_single_of_zero_first h0 hw)
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    rw [mem_support_iff, not_not] at h
    simp [h]

theorem exists_factor_X_zero {R : MvPolynomial (Fin 2) K} (h : ∀ d ∈ R.support, 1 ≤ d 0) :
    ∃ Q, R = X 0 * Q := by
  refine ⟨∑ d ∈ R.support, monomial (d - Finsupp.single 0 1) (R.coeff d), ?_⟩
  rw [Finset.mul_sum]
  refine R.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (h d hd))]

theorem homogeneous_of_X_zero_mul {Q : MvPolynomial (Fin 2) K} {k : ℕ}
    (h : (X 0 * Q).IsHomogeneous k) : Q.IsHomogeneous (k - 1) := by
  intro d hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_fin_two] at hw ⊢
  simp at hw
  all_goals omega

theorem eq_zero_of_X_mul_homogeneous {Q : MvPolynomial (Fin 2) K} (h : (X 0 * Q).IsHomogeneous 0) : Q = 0 := by
  ext d
  by_contra hd
  have hd' : Q.coeff d ≠ 0 := by simpa using hd
  have hc : (X 0 * Q).coeff (Finsupp.single 0 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have hw := h hc
  rw [weight_one_fin_two] at hw
  simp at hw

theorem homogeneous_factorization {P : MvPolynomial (Fin 2) K} {k : ℕ} (hP : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial (Fin 2) K, Q.IsHomogeneous (k - 1) ∧ (k = 0 → Q = 0) ∧
      P = C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k + X 0 * Q := by
  have hm : (C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k : MvPolynomial (Fin 2) K).IsHomogeneous k :=
    homogeneous_binary_eval (isHomogeneous_X_pow _ _) _
  have hR := hP.sub hm
  have hsupp : ∀ d ∈ (P - C (P.coeff (Finsupp.single 1 k)) * X 1 ^ k).support, 1 ≤ d 0 := by
    intro d hd
    by_contra h0
    have hw := hR (mem_support_iff.1 hd)
    rw [weight_one_fin_two] at hw
    have hd' := eq_single_of_zero_first (by omega) hw
    subst hd'
    exact (mem_support_iff.1 hd) (by simp [coeff_X_pow])
  obtain ⟨Q, hQ⟩ := exists_factor_X_zero hsupp
  rw [hQ] at hR
  refine ⟨Q, homogeneous_of_X_zero_mul hR, fun hk => ?_, ?_⟩
  · subst hk
    exact eq_zero_of_X_mul_homogeneous hR
  · rw [← hQ]
    ring

theorem homogeneous_bezout_decomp_holds : HomogeneousDivisionStatement := by
  intro K _ Δ δ T n L hΔ hDeltaDeg hL F hF
  have hz : ∀ m, (0 : MvPolynomial (Fin 2) K).IsHomogeneous m := fun m d hd => absurd (by simp) hd
  let M : MvPolynomial (Fin 2) K → Prop := fun G => ∃ A B : MvPolynomial (Fin 2) K,
    G = A * Δ ^ T + B * X 0 ^ (n + 1) ∧ A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))
  have hMZero : M 0 := ⟨0, 0, by ring, hz _, hz _⟩
  have hMAdd : ∀ G G', M G → M G' → M (G + G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A + A', B + B', by ring, hA.add hA', hB.add hB'⟩
  have hMSub : ∀ G G', M G → M G' → M (G - G') := by
    rintro G G' ⟨A, B, rfl, hA, hB⟩ ⟨A', B', rfl, hA', hB'⟩
    exact ⟨A - A', B - B', by ring, hA.sub hA', hB.sub hB'⟩
  have hMSmul : ∀ (c : K) G, M G → M (C c * G) := by
    rintro c G ⟨A, B, rfl, hA, hB⟩
    exact ⟨C c * A, C c * B, by ring, homogeneous_binary_eval hA c, homogeneous_binary_eval hB c⟩
  have hPowHomog : (Δ ^ T).IsHomogeneous (T * δ) := by
    rw [mul_comm]
    exact hΔ.pow T
  obtain ⟨G, hG, hGEval, hGSplit⟩ := homogeneous_factorization hPowHomog
  rw [← dehomogenize_pow_eq hPowHomog, map_pow] at hGSplit
  have hc : eval ![0, 1] Δ ^ T ≠ 0 := pow_ne_zero _ hDeltaDeg
  have hcc : C (eval ![0, 1] Δ ^ T)⁻¹ * C (eval ![0, 1] Δ ^ T) = (1 : MvPolynomial (Fin 2) K) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have key : ∀ r i, L - i = r → i ≤ L → ∀ H : MvPolynomial (Fin 2) K, H.IsHomogeneous (L - i) →
      M (X 0 ^ i * H) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro i hr hi H hH
    by_cases hBounds2 : n + 1 ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + (n + 1) := ⟨i - (n + 1), by omega⟩
      have hB := (isHomogeneous_X_pow (R := K) (0 : Fin 2) j).mul hH
      have e : j + (L - (j + (n + 1))) = L - (n + 1) := by omega
      rw [e] at hB
      exact ⟨0, X 0 ^ j * H, by ring, hz _, hB⟩
    · obtain ⟨H', hHHomog, hHEval, hHSplit⟩ := homogeneous_factorization hH
      obtain ⟨m, hm⟩ : ∃ m, L - i = m + T * δ := ⟨L - i - T * δ, by omega⟩
      have h2 : M (X 0 ^ (i + 1) * H') := by
        by_cases hDiffZero : L - i = 0
        · rw [hHEval hDiffZero, mul_zero]
          exact hMZero
        · have e : L - i - 1 = L - (i + 1) := by omega
          rw [e] at hHHomog
          exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) H' hHHomog
      have h1 : M (X 0 ^ i * X 1 ^ (L - i)) := by
        have hA := homogeneous_binary_eval ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
          (isHomogeneous_X_pow (R := K) (1 : Fin 2) m)) (eval ![0, 1] Δ ^ T)⁻¹
        have e : i + m = L - T * δ := by omega
        rw [e] at hA
        have hMMonomial : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T) :=
          ⟨_, 0, by ring, hA, hz _⟩
        have hMProduct : M (C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G))) := by
          refine hMSmul _ _ ?_
          by_cases hProdZero4 : T * δ = 0
          · rw [hGEval hProdZero4, mul_zero, mul_zero]
            exact hMZero
          · have hXGHomog := (isHomogeneous_X_pow (R := K) (1 : Fin 2) m).mul hG
            have e' : m + (T * δ - 1) = L - (i + 1) := by omega
            rw [e'] at hXGHomog
            exact ih (L - (i + 1)) (by omega) (i + 1) rfl (by omega) _ hXGHomog
        have heq : X 0 ^ i * X 1 ^ (L - i) = C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m) * Δ ^ T -
            C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ (i + 1) * (X 1 ^ m * G)) := by
          rw [hm]
          linear_combination (-(C (eval ![0, 1] Δ ^ T)⁻¹ * (X 0 ^ i * X 1 ^ m))) * hGSplit +
            (-(X 0 ^ i * X 1 ^ m * X 1 ^ (T * δ))) * hcc
        rw [heq]
        exact hMSub _ _ hMMonomial hMProduct
      have e : X 0 ^ i * H = C (H.coeff (Finsupp.single 1 (L - i))) * (X 0 ^ i * X 1 ^ (L - i)) +
          X 0 ^ (i + 1) * H' := by
        conv_lhs => rw [hHSplit]
        ring
      rw [e]
      exact hMAdd _ _ (hMSmul _ _ h1) h2
  have hF' : F.IsHomogeneous (L - 0) := by rwa [Nat.sub_zero]
  obtain ⟨A, B, hAB, hA, hB⟩ := key (L - 0) 0 rfl (Nat.zero_le L) F hF'
  rw [pow_zero, one_mul] at hAB
  exact ⟨A, B, hAB, hA, hB⟩

end ArithmeticCore.D
