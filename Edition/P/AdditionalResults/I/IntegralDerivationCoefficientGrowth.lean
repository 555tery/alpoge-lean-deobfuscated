/- Reading edition
Bounds total degree and coefficient norm after embedding a four-variable polynomial,
iterating an integer directional derivation and substituting zeros or variables.
-/

import Mathlib
import P.AdditionalResults.I.IntegralDirectionalDerivativeModel
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.G MvPolynomial

noncomputable section

lemma coeffNorm_X {σ : Type} (s : σ) : mvPolynomialCoeffNorm (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, Bounds20.coeff_norm_monomial4]; rfl

lemma coeff_norm_mul_three_le {σ : Type} (a b c : MvPolynomial σ ℤ) : mvPolynomialCoeffNorm (a * b * c) ≤ mvPolynomialCoeffNorm a * mvPolynomialCoeffNorm b * mvPolynomialCoeffNorm c :=
  (Bounds20.coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul_right _ (Bounds20.coeff_norm_mul_le4 _ _))

lemma cubic_derivative_coeff_norm_le (i : Fin 4) : mvPolynomialCoeffNorm (hFixedPair i) ≤ 6 := by
  have h1 : mvPolynomialCoeffNorm (C 3 * xVar i ^ 2) ≤ 3 := by
    refine (Bounds20.coeff_norm_mul_le4 _ _).trans ?_
    rw [Bounds20.coeff_norm_const]
    have := Bounds20.coeff_norm_pow_le3 (xVar i) 2
    rw [xVar, coeffNorm_X, one_pow] at this
    rw [xVar]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : mvPolynomialCoeffNorm (C 2 * rootDataVar (coordIndex5 i) * xVar i) ≤ 2 := by
    refine (coeff_norm_mul_three_le _ _ _).trans ?_
    rw [Bounds20.coeff_norm_const, rootDataVar, xVar, coeffNorm_X, coeffNorm_X]; simp
  have h3 : mvPolynomialCoeffNorm (rootDataVar (linearCoeffIndex i)) ≤ 1 := by rw [rootDataVar, coeffNorm_X]
  unfold hFixedPair
  refine (Bounds20.coeffNorm_add_le9 _ _).trans ?_
  refine (Nat.add_le_add_right (Bounds20.coeffNorm_add_le9 _ _) _).trans ?_
  omega

lemma cubic_derivative_total_degree_le (i : Fin 4) : (hFixedPair i).totalDegree ≤ 2 := by
  unfold hFixedPair xVar rootDataVar
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma integral_derivation_apply (v : Fin 4 → ℤ) (P : IsRootOfBoundedPoly) :
    integralDirectionalDerivation v P = ∑ i, C (v i) * (C 2 * yVar i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      hFixedPair i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [integralDirectionalDerivation, sum_derivations_apply, Derivation.smul_apply, hZDepends, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma integral_derivation_bounds (v : Fin 4 → ℤ) (P : IsRootOfBoundedPoly) :
    mvPolynomialCoeffNorm (integralDirectionalDerivation v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * mvPolynomialCoeffNorm P ∧
      (integralDirectionalDerivation v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := CyclicIsogenyBounds.G.polynomial_partial_derivative_bounds
  rw [integral_derivation_apply]
  constructor
  · refine (Bounds20.coeff_norm_sum_le7 _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Bounds20.coeff_norm_mul_le4 _ _).trans ?_
    rw [Bounds20.coeff_norm_const]
    have ha : mvPolynomialCoeffNorm (C 2 * yVar i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * mvPolynomialCoeffNorm P) := by
      refine (coeff_norm_mul_three_le _ _ _).trans ?_
      rw [Bounds20.coeff_norm_const, yVar, coeffNorm_X]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : mvPolynomialCoeffNorm (hFixedPair i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * mvPolynomialCoeffNorm P) :=
      (Bounds20.coeff_norm_mul_le4 _ _).trans
        (Nat.mul_le_mul (cubic_derivative_coeff_norm_le i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((Bounds20.coeffNorm_add_le9 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * mvPolynomialCoeffNorm _ ≤ (v i).natAbs * (2 * (P.totalDegree * mvPolynomialCoeffNorm P) +
          6 * (P.totalDegree * mvPolynomialCoeffNorm P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * mvPolynomialCoeffNorm P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, yVar, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := cubic_derivative_total_degree_le i
      omega

lemma iterate_bounds (v : Fin 4 → ℤ) (P : IsRootOfBoundedPoly) (j : ℕ) :
    ((⇑(integralDirectionalDerivation v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      mvPolynomialCoeffNorm ((⇑(integralDirectionalDerivation v))^[j] P) ≤
        mvPolynomialCoeffNorm P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := integral_derivation_bounds v ((⇑(integralDirectionalDerivation v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(integralDirectionalDerivation v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * mvPolynomialCoeffNorm Q
        ≤ S * (P.totalDegree + 2 * j) * (mvPolynomialCoeffNorm P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = mvPolynomialCoeffNorm P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ mvPolynomialCoeffNorm P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma zero_or_var_bounds {s : MvPolynomial (Fin 9) ℤ} (h : IsVariableOrZero s) : mvPolynomialCoeffNorm s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [mvPolynomialCoeffNorm]
  · rw [coeffNorm_X, totalDegree_X]; simp

lemma bind_coeff_norm_and_degree_le {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, mvPolynomialCoeffNorm (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    mvPolynomialCoeffNorm (bind₁ lam P) ≤ mvPolynomialCoeffNorm P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := CyclicIsogenyBounds.G.polynomial_substitution_bounds σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma rename_x_vars_bounds (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename firstEmbed F).totalDegree ≤ 4 * D ∧ mvPolynomialCoeffNorm (rename firstEmbed F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename firstEmbed F = bind₁ (fun i => X (firstEmbed i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → IsRootOfBoundedPoly) firstEmbed F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := bind_coeff_norm_and_degree_le (fun i => (X (firstEmbed i) : IsRootOfBoundedPoly))
    (fun s => by rw [coeffNorm_X, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (hdeg i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold mvPolynomialCoeffNorm
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem substituted_iterate_derivation_bounds (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, IsVariableOrZero (lam s)) :
    (bind₁ lam ((⇑(integralDirectionalDerivation v))^[k] (rename firstEmbed F))).totalDegree ≤ 4 * D + 2 * k ∧
      mvPolynomialCoeffNorm (bind₁ lam ((⇑(integralDirectionalDerivation v))^[k] (rename firstEmbed F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨hDT, hDTSecond⟩ := rename_x_vars_bounds D T F hdeg hc
  obtain ⟨hN0, hn1⟩ := iterate_bounds v (rename firstEmbed F) k
  obtain ⟨hn2, hN2Second⟩ := bind_coeff_norm_and_degree_le lam (fun s => zero_or_var_bounds (hl s)) ((⇑(integralDirectionalDerivation v))^[k] (rename firstEmbed F))
  refine ⟨hN2Second.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul hDTSecond (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic
