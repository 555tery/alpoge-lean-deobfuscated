/- Reading edition
Bounds total degrees of substituted model polynomials, their derivatives, log-derivative
directions, guard products and minor determinants linearly in the size parameter, and
checks the resulting sum stays below the base growth function.
-/

module
public import P.Arithmetic.T.TangentEliminationAndHomogenization

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.boundCondition
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.isTangentSolution

section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (coeffs11 : γ → k)

omit [Fintype γ] in
theorem totalDegree_eval2_le (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (coeffs11 g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (coeffs11 g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _

omit [Fintype γ] in
theorem total_degree_subst_le_of_coeff (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst coeffs11 h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := totalDegree_eval2_le coeffs11 (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega

omit [Fintype γ] in
theorem totalDegree_subst_le_two_mul {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : UnivariateCoefficientBound g h) : (subst coeffs11 h).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_of_coeff coeffs11 h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega

omit [Fintype γ] in
theorem totalDegree_subst_derivative_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : UnivariateCoefficientBound g h) : (subst coeffs11 (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_of_coeff coeffs11 _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega

theorem total_degree_pderiv_le {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self

omit [Fintype γ] in
theorem coeff_sum_monomial_pderiv (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

omit [Fintype γ] in
theorem totalDegree_subst_pderiv_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : UnivariateCoefficientBound g h)
    (m : γ ⊕ Fin s) : (subst coeffs11 (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine total_degree_subst_le_of_coeff coeffs11 _ _ fun n hn => ?_
  rw [coeff_sum_monomial_pderiv] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (total_degree_pderiv_le m (h.coeff n)).trans (hh.2 n).1
  omega

theorem totalDegree_dirDeriv_le {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : UnivariateCoefficientBound g h)
    (ζ : γ ⊕ Fin s → k) : (coeffDirectionalDerivPoly coeffs11 ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_subst_pderiv_le coeffs11 hh m

omit [Fintype σ] [DecidableEq σ] in
theorem totalDegree_logDeriv_le {g : ℕ} (hW : UnivariateCoefficientBound g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : UnivariateCoefficientBound g h) (ζ : γ ⊕ Fin s → k) : (residueNumerator 𝒮 coeffs11 ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_dirDeriv_le coeffs11 hh ζ
    have := totalDegree_subst_derivative_le coeffs11 hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_subst_derivative_le coeffs11 hh
    have := totalDegree_dirDeriv_le coeffs11 hW ζ
    omega

omit [Fintype γ] [DecidableEq σ] in
theorem totalDegree_guard_le {g : ℕ} (hW : UnivariateCoefficientBound g 𝒮.W) (hB : UnivariateCoefficientBound g 𝒮.B)
    (hA : ∀ l, UnivariateCoefficientBound g (𝒮.A l)) : (commonDenominator4 𝒮 coeffs11).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst coeffs11 (Polynomial.derivative 𝒮.W)) (subst coeffs11 𝒮.B)
  have h2 := totalDegree_subst_derivative_le coeffs11 hW
  have h3 := totalDegree_subst_le_two_mul coeffs11 hB
  have h4 : (∏ l, subst coeffs11 (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => totalDegree_subst_le_two_mul coeffs11 (hA l)).trans ?_
    simp
  nlinarith

theorem totalDegree_directionPoly_le {g : ℕ} (hW : UnivariateCoefficientBound g 𝒮.W) (hB : UnivariateCoefficientBound g 𝒮.B)
    (hA : ∀ l, UnivariateCoefficientBound g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (logDerivNumerator 𝒮 coeffs11 ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (residueNumerator 𝒮 coeffs11 ζ (𝒮.A l) * subst coeffs11 𝒮.B - residueNumerator 𝒮 coeffs11 ζ 𝒮.B * subst coeffs11 (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_logDeriv_le 𝒮 coeffs11 hW (hA l) ζ
      have := totalDegree_subst_le_two_mul coeffs11 hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_logDeriv_le 𝒮 coeffs11 hW hB ζ
      have := totalDegree_subst_le_two_mul coeffs11 (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst coeffs11 (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => totalDegree_subst_le_two_mul coeffs11 (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith

theorem totalDegree_minorDet_le {g : ℕ} (hW : UnivariateCoefficientBound g 𝒮.W) (hB : UnivariateCoefficientBound g 𝒮.B)
    (hA : ∀ l, UnivariateCoefficientBound g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (jacobianMinorNumerator 𝒮 coeffs11 I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [jacobianMinorNumerator, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => totalDegree_directionPoly_le 𝒮 coeffs11 hW hB hA _ _).trans ?_
  simp

theorem degree_sum_le_baseGrowth {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ baseGrowth a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))

theorem log_deriv_total_degrees_le_base_growth {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.Size2 ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (derivCoeffs4 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst coeffs11 𝒮.W).totalDegree ≤ baseGrowth a g ∧ (commonDenominator4 𝒮 coeffs11 * jacobianMinorNumerator 𝒮 coeffs11 I).totalDegree ≤ baseGrowth a g ∧
      (eliminatedLogDerivNumerator 𝒮 coeffs11 derivCoeffs4 I l).totalDegree ≤ baseGrowth a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hBound := degree_sum_le_baseGrowth (g := g) (hs.trans (by omega)) hN
  have hD := totalDegree_guard_le 𝒮 coeffs11 hW hB hA
  have hM := fun I => totalDegree_minorDet_le 𝒮 coeffs11 hW hB hA I
  have hL := fun ζ l => totalDegree_directionPoly_le 𝒮 coeffs11 hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (totalDegree_subst_le_two_mul coeffs11 hW).trans (le_trans ?_ hBound)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans hBound)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans hBound)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans hBound)
end Degrees
end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.boundCondition
