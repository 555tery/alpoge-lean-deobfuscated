/- Reading edition
Uses support congruences, polynomial expansion and minimal polynomial divisibility to
derive a strict weight inequality or classify the exceptional root multiplicity cases.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open Polynomial

namespace WeightedMultiplicityCases

theorem exists_second_exponent_of_edge_support {f : BinaryPolynomial2} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (edgePolynomial f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, edgePolynomial, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at hNonzero
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact hNonzero (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem exists_coprime_nat_numerator {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem den_dvd_slice_support_gap {f : BinaryPolynomial2} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (edgePolynomial f lam μ).support)
    (hj : i + s ∈ (edgePolynomial f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := exists_second_exponent_of_edge_support hi
  obtain ⟨b, hb⟩ := exists_second_exponent_of_edge_support hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem exists_pow_mul_expand_of_support {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (hLow4 : ∀ d < t, E.coeff d = 0)
    (homogeneous_eq_span_variable_pow : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, hWithin⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr hLow4
  refine ⟨contract q E₁, ?_⟩
  rw [hWithin]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra hNonzero
    apply h
    apply homogeneous_eq_span_variable_pow
    rw [hWithin, coeff_X_pow_mul]
    exact hNonzero

theorem root_multiplicity_pow_sub_const_le_one {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem root_multiplicity_pow_le {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := root_multiplicity_pow_le hF h1 m
    omega

theorem root_multiplicity_expand_le {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have hExp : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have hNonzero : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [hExp] at hNonzero ⊢
  rw [rootMultiplicity_mul hNonzero, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact root_multiplicity_pow_le (X_pow_sub_C_ne_zero hq _) (root_multiplicity_pow_sub_const_le_one ha hq) _
  · simpa [IsRoot] using hH₁

theorem minpoly_pow_dvd_of_root_multiplicity {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have hGAux2 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have hRoot5 : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos hGAux2] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b hRoot5
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (minpoly_pow_dvd_of_root_multiplicity hb k G₁ hG₁ (by omega))

theorem weight_inequality_or_exceptional_cases {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (hLamNonneg : 0 < lam) (hOneLeLam : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hDistLe5 : P = 1 → 2 ≤ d)
    (projHeight_factorial : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have hMAux6 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have hNatDegEq : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ projHeight_factorial
    rw [hMAux6]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have hqLeQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have hPrimeBound : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have hBase4 : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have hqAux2 : q = P := by exact_mod_cast hP
    rw [hqAux2] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have hTwoLePd : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have hPOne : P = 1 := by omega
      have := hDistLe5 hPOne
      rw [hPOne]
      omega
    · nlinarith
  have hQAux4 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases hOneLeLam.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := hBase4 heq
        have hd' := hDistLe5 hP'
        rw [hP', one_mul] at hNatDegEq
        have hCubeLe2 : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have hPdLeTwo : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := hNatDegEq.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have hPdEqTwo : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [hPdEqTwo]
        omega
      have hMuUpper : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with hkBound6 | hkBound6
      · have hkBound5 : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, hkBound5, rfl⟩
        rw [hMuUpper, hkBound5]
        norm_num
      · have hTwoLeKCast : (2 : ℚ) ≤ k := by exact_mod_cast hkBound6
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at hPdEqTwo
            omega
          · right
            have hBasicBound : d ≤ 1 := by nlinarith
            have hdNonneg : d ≠ 0 := by rintro rfl; simp at hPdEqTwo
            have hDegreeLe : d = 1 := by omega
            rw [hDegreeLe] at hPdEqTwo
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases hOneLeLam.lt_or_eq with hlt | heq
          · left
            have hTwoLe7 : 2 ≤ q := by
              by_contra h2
              have hqLower : q = 1 := by omega
              rw [hqLower, hP'] at hP
              push_cast at hP
              linarith
            have hQBoundCast : (2 : ℚ) ≤ q := by exact_mod_cast hTwoLe7
            rw [hP'] at hP
            push_cast at hP
            have hExp : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ hqLeQ.le
            rw [hExp, hMuUpper]
            nlinarith
          · right; right; right; left
            exact ⟨heq, hMuUpper, hkBound6, hd'⟩
        · have hq3 : 3 ≤ q := by
            have hTwoLe7 : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨hCurve4, hTwoPow2⟩ := hc
            right; left
            refine ⟨?_, ?_, hTwoPow2⟩
            · rw [hCurve4] at hP
              push_cast at hP
              linarith
            · rw [hMuUpper, hTwoPow2]
              norm_num
          · left
            have hkEq : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have hKQCast : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast hkEq
            push_cast at hKQCast
            have hExp : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ hqLeQ.le
            rw [hExp, hMuUpper]
            nlinarith
  · have hLocalAux4 : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases hOneLeLam.lt_or_eq with hlt  | heq
    · left
      have hTwoK : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ hTwoLePd
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast hTwoK
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := hBase4 heq
      have hd' := hDistLe5 hP'
      rw [hP', one_mul] at hNatDegEq
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with hDAux11 | hCubeLe2
      · rw [hDAux11] at hNatDegEq
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast hNatDegEq
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl hDAux11⟩
      · left
        have hThreeKLe : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ hCubeLe2
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast hThreeKLe
        push_cast at this
        rw [heq]
        linarith

end WeightedMultiplicityCases

open WeightedMultiplicityCases in
theorem weighted_root_multiplicity_cases : ExceptionalRootCases := by
  intro f lam μ a _ hLamNonneg hOneLeLam ha0 hk hnot
  have hMapPolyNeZero : (edgePolynomial f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [edgeRootMultiplicity, h] at hk
  have hE : edgePolynomial f lam μ ≠ 0 := fun h => hMapPolyNeZero (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := exists_coprime_nat_numerator hLamNonneg
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := exists_pow_mul_expand_of_support (E := edgePolynomial f lam μ) (t := (edgePolynomial f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => den_dvd_slice_support_gap hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have hMapGNeZero2 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hGNeZero
  have hkLeG : edgeRootMultiplicity f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have hProdBound : (X ^ (edgePolynomial f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr hMapGNeZero2)
    have hMult : edgeRootMultiplicity f lam μ a = ((edgePolynomial f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [hMult]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul hProdBound, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact root_multiplicity_expand_le hMapGNeZero2 ha0.ne' hq
  have hRoot5 : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos hMapGNeZero2] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, hGNeZero, hRoot5⟩
  have hBasicBound : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have projHeight_factorial : edgeRootMultiplicity f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := minpoly_pow_dvd_of_root_multiplicity hint _ G hGNeZero hkLeG
    have := natDegree_le_of_dvd hdvd hGNeZero
    rwa [natDegree_pow] at this
  have hDistLe5 : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (edgePolynomial f lam μ).natDegree =
      (edgePolynomial f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr hGNeZero), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := exists_second_exponent_of_edge_support (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := exists_second_exponent_of_edge_support (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases weight_inequality_or_exceptional_cases hLamNonneg hOneLeLam hP hq hcop hk hBasicBound hDistLe5
      projHeight_factorial hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end ArithmeticCore.Deduction2.BinaryValues2
