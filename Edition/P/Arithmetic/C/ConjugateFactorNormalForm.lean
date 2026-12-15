/- Reading edition
Reduces a polynomial with conjugate leading factors to a special algebraic form or shifted
coordinates with explicit restrictions on its monomial support.
-/

module
public import P.Arithmetic.A.AffineFactorCoordinateChanges

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace ConjugateFactorReduction
open MvPolynomial

variable {K : Type*} [Field K]

def monoExp2 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem binary_exponent_zero2 (i j : ℕ) : monoExp2 i j 0 = i := by simp [monoExp2]

@[simp] theorem mono_exp_apply_one (i j : ℕ) : monoExp2 i j 1 = j := by simp [monoExp2]

theorem eq_binary_exponent (m : Fin 2 →₀ ℕ) : m = monoExp2 (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem const_mul_product_pow_eq_monomial (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (monoExp2 n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem total_degree_affine_linear_le_one (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem total_degree_inverse_substitution_le (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (inverseAffineFactorSubstitution α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply total_degree_aeval_le_of_degree_le_one9
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact total_degree_affine_linear_le_one _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact total_degree_affine_linear_le_one _ _ _

theorem exists_asymmetric_conjugate_normal_form [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (hTauAlpha : τ α = α')
    (hTauAux13 : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : BinaryPolynomial2) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    IsCompositeOrQuadraticNorm f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = affineFactorSubstitution α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have hkReal : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTauAlphaPrime : τ α' = α := by rw [← hTauAlpha, hTauAux13]
  set hRNonneg3 := inverseAffineFactorSubstitution α α' 0 0 R with hAdjoinDef
  have hRBound : hRNonneg3.totalDegree < 2 * k := (total_degree_inverse_substitution_le _ _ _ _ R).trans_lt hR
  set hFirstFamily := monomial (monoExp2 k k) (ι c) + hRNonneg3 with hFieldDef2
  have hF0 : affineFactorSubstitution α α' 0 0 hFirstFamily = map ι f := by
    rw [hFieldDef2, map_add, hAdjoinDef, factor_substitution_apply_inverse hαα', hf, ← const_mul_product_pow_eq_monomial]
    simp [affineFactorSubstitution]
  have hTotalDegreeBound : hFirstFamily.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ hRBound.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, binary_exponent_zero2, mono_exp_apply_one]
    omega
  set ρ := hRNonneg3.coeff (monoExp2 (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) hFirstFamily with hFDef
  have hF : map ι f = affineFactorSubstitution α α' b (τ b) F := by rw [hFDef, factor_substitution_shift, hF0]
  have hDegreeThreshold : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if monoExp2 k k = m then ι c else 0 := by
    intro m hm
    rw [hFDef, coeff_shift_eq_of_total_degree_le _ _ _ _ (hTotalDegreeBound.trans hm), hFieldDef2,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (hRBound.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have hEq5 : F.coeff (monoExp2 (k - 1) k) = 0 := by
    rw [hFDef, hFieldDef2, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_shift_monomial,
      coeff_shift_eq_of_total_degree_le _ _ _ _ (by simp only [binary_exponent_zero2, mono_exp_apply_one]; omega)]
    simp only [binary_exponent_zero2, mono_exp_apply_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have hMapCast2 : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (affineFactorSubstitution α α' b (τ b)) from
      fun p q hpq => by
        simpa [inverse_factor_substitution_apply hαα'] using congrArg (inverseAffineFactorSubstitution α α' b (τ b)) hpq)
    have h := map_factor_substitution τ α α' b (τ b) F
    rw [hTauAlpha, hTauAlphaPrime, hTauAux13, ← hF, hMapCast2] at h
    rw [factor_substitution_swap, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have hSwapZero2 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have hSwapOne3 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have hKLe : F.coeff (monoExp2 k k) = ι c := by
    rw [hDegreeThreshold _ (by simp only [binary_exponent_zero2, mono_exp_apply_one]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨monoExp2 k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have hNonzero : monoExp2 k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, hDegreeThreshold m hcon.1] at hm
      simp [hNonzero] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, eq_binary_exponent m, h1, show m 0 = k - 1 by omega, hEq5] at hm
      exact hm rfl
    · rw [mem_support_iff, hKLe]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [hSwapZero2, hSwapOne3] at this
      omega
    have hFixed42 : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [hSwapZero2, hdiag m hm]
      · simp [hSwapOne3, hdiag m hm]
    set AnalyticCoverData : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have hAevalProd : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) AnalyticCoverData = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : monoExp2 (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, const_mul_product_pow_eq_monomial, e]
    have hCoeffFixed : ∀ n, τ (AnalyticCoverData.coeff n) = AnalyticCoverData.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [hFixed42 m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = AnalyticCoverData := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (hCoeffFixed n)
    have hPBound4 : AnalyticCoverData.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (monoExp2 k k)]
      · simp [hKLe]
      · intro m hm hNonzero
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) hNonzero
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [hKLe]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← hPBound4, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := affineFactorSubstitution α α' b (τ b) (X 0 * X 1) with hst
    have hMapSt : map τ st = st := by
      rw [hst, map_factor_substitution, hTauAlpha, hTauAlphaPrime, hTauAux13]
      simp only [affineFactorSubstitution, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, hMapSt])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← hAevalProd, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end ConjugateFactorReduction
end ArithmeticCore.Deduction2.BinaryValues2
