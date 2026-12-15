/- Reading edition
Develops arithmetic bounds for quotients of evaluated integer polynomials and applies them
to coefficient polynomial evaluations, implicit derivatives, and scaled logarithmic
derivatives.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem quot_of_size_mono {g g' : ℕ} {x : K} (h : g ≤ g') (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  exact ⟨a, b, PolynomialBoundProperties.polynomial_bound_mono h ha, PolynomialBoundProperties.polynomial_bound_mono h hb, hNonneg6, hab⟩

theorem bounded_one3 (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have := PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem quot_of_size_aeval {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) : QuotOfSize2 g w (aeval w P) :=
  ⟨P, 1, hP, bounded_one3 g, by simp, by simp⟩

theorem quot_of_size_coord (i : τ) : QuotOfSize2 1 w (w i) := by
  simpa using quot_of_size_aeval (w := w) (PolynomialBoundProperties.bounded_X i)

theorem quot_of_size_zero (g : ℕ) : QuotOfSize2 g w (0 : K) := by
  simpa using quot_of_size_aeval (w := w) (PolynomialBoundProperties.bounded_zero (σ := τ) g)

theorem quot_of_size_mul {g g' : ℕ} {x y : K} (hx : QuotOfSize2 g w x) (hy : QuotOfSize2 g' w y) :
    QuotOfSize2 (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hDegEq16, hab'⟩ := hy
  refine ⟨a * a', b * b', PolynomialBoundProperties.bounded_mul44 ha ha', PolynomialBoundProperties.bounded_mul44 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hNonneg6 hDegEq16
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem quot_of_size_add {g g' : ℕ} {x y : K} (hx : QuotOfSize2 g w x) (hy : QuotOfSize2 g' w y) :
    QuotOfSize2 (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hDegEq16, hab'⟩ := hy
  have h1 := PolynomialBoundProperties.bounded_mul44 ha hb'
  have h2 := PolynomialBoundProperties.bounded_mul44 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', PolynomialBoundProperties.bounded_add2 h1 h2,
    PolynomialBoundProperties.polynomial_bound_mono (Nat.le_succ _) (PolynomialBoundProperties.bounded_mul44 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hNonneg6 hDegEq16
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem quot_of_size_neg {g : ℕ} {x : K} (hx : QuotOfSize2 g w x) : QuotOfSize2 g w (-x) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  exact ⟨-a, b, PolynomialBoundProperties.bounded_neg2 ha, hb, hNonneg6, by rw [map_neg, ← hab]; ring⟩

theorem quot_of_size_sub {g g' : ℕ} {x y : K} (hx : QuotOfSize2 g w x) (hy : QuotOfSize2 g' w y) :
    QuotOfSize2 (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using quot_of_size_add hx (quot_of_size_neg hy)

theorem quot_of_size_div {g g' : ℕ} {x y : K} (hx : QuotOfSize2 g w x) (hy : QuotOfSize2 g' w y) (hy0 : y ≠ 0) :
    QuotOfSize2 (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hDegEq16, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hDegEq16 hy0
  refine ⟨a * b', b * a', PolynomialBoundProperties.bounded_mul44 ha hb', PolynomialBoundProperties.bounded_mul44 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hNonneg6 ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem quot_of_size_pow {g : ℕ} {x : K} (hx : QuotOfSize2 g w x) (k : ℕ) : QuotOfSize2 (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, PolynomialBoundProperties.bounded_pow ha k, PolynomialBoundProperties.bounded_pow hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hNonneg6
  · rw [map_pow, map_pow, ← hab]; ring

theorem quot_of_size_sum {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, QuotOfSize2 g w (f i)) :
    QuotOfSize2 (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using quot_of_size_zero (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine quot_of_size_mono (le_of_eq (by ring)) (quot_of_size_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem eval_params_vars_eq_aeval_rename {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : ArithmeticCore.V.evaluationHom2 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [ArithmeticCore.V.evaluationHom2, aeval_def, algebraMap_int_eq]

theorem quot_of_size_eval_params_vars {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : Bounded2 m Q) : QuotOfSize2 m w (ArithmeticCore.V.evaluationHom2 c t Q) := by
  rw [eval_params_vars_eq_aeval_rename c t φ hφ]
  exact quot_of_size_aeval (PolynomialBoundProperties.bounded_rename25 hQ φ)

theorem quot_of_size_eval_coeff_poly {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (hTheta13 : QuotOfSize2 m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : UnivariateCoefficientBound m P) :
    QuotOfSize2 ((m + 1) ^ 3) w (ArithmeticCore.V.evalCoeffPoly c t ϑ P) := by
  unfold ArithmeticCore.V.evalCoeffPoly
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine quot_of_size_mono ?_ (quot_of_size_sum (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact quot_of_size_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (quot_of_size_mul (quot_of_size_eval_params_vars c t φ hφ (hP.2 i)) (quot_of_size_pow hTheta13 i))

theorem univariate_coefficient_bound_derivative4 {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : UnivariateCoefficientBound m P) :
    UnivariateCoefficientBound (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine PolynomialBoundProperties.bounded_mul44 (hP.2 _) (PolynomialBoundProperties.bounded_c_of_nat_abs_le ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact PolynomialBoundProperties.bounded_zero _

theorem coeff_sum_monomial_pderiv {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem univariate_bound_coeffwise_pderiv {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : UnivariateCoefficientBound m P) : UnivariateCoefficientBound (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sum_monomial_pderiv, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [coeff_sum_monomial_pderiv]
    exact PolynomialBoundProperties.bounded_pderiv (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem quot_of_size_residue_ratio (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, QuotOfSize2 1 w (z k))
    (hTheta13 : QuotOfSize2 g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : UnivariateCoefficientBound g₀ f)
    (hW : UnivariateCoefficientBound g₀ 𝒮.W) (hDerivNe15 : ArithmeticCore.V.evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    QuotOfSize2 (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.residueRatio c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have hGDouble : QuotOfSize2 (2 * g₀) w ϑ := quot_of_size_mono (by omega) hTheta13
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), UnivariateCoefficientBound g₀ h →
      QuotOfSize2 ((card γ + s) * (H + 2)) w
        (∑ k, z k * ArithmeticCore.V.evalCoeffPoly c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := quot_of_size_sum (g := 1 + H) Finset.univ _ fun k _ =>
      quot_of_size_mul (hz k) (quot_of_size_eval_coeff_poly c t φ hφ hGDouble (univariate_bound_coeffwise_pderiv k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact quot_of_size_mono (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), UnivariateCoefficientBound g₀ h →
      QuotOfSize2 H w (ArithmeticCore.V.evalCoeffPoly c t ϑ (Polynomial.derivative h)) := fun h hh =>
    quot_of_size_eval_coeff_poly c t φ hφ hGDouble (univariate_coefficient_bound_derivative4 hh)
  have key := quot_of_size_sub (hd f hf) (quot_of_size_div (quot_of_size_mul (hE f hf) (hd _ hW)) (hE _ hW) hDerivNe15)
  exact quot_of_size_mono (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem quot_of_size_scaled_log_deriv {τ : Type} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : UnivariateCoefficientBound g₀ 𝒮.W) (hB : UnivariateCoefficientBound g₀ 𝒮.B)
    (hA : UnivariateCoefficientBound g₀ (𝒮.A l)) (hTheta13 : QuotOfSize2 g₀ w ϑ) (hreg : 𝒮.Regular2 c t ϑ) :
    QuotOfSize2 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.logDeriv4 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, QuotOfSize2 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quot_of_size_coord (w := w) (ζ k)
    · exact quot_of_size_zero 1
  have hRegL := hreg.2.2 l
  unfold ScaledEmbedding.coord2 at hRegL
  have hNeZero : ArithmeticCore.V.evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hRegL; exact hRegL rfl
  have hB0 : ArithmeticCore.V.evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hRegL; exact hRegL rfl
  have hPowLe := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_of_size_eval_coeff_poly c t φ hφ hTheta13 hA)
  have hPowLe2 := quot_of_size_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quot_of_size_eval_coeff_poly c t φ hφ hTheta13 hB)
  have hsA := quot_of_size_residue_ratio 𝒮 c t ϑ _ φ hφ hz hTheta13 hA hW hreg.2.1
  have hsB := quot_of_size_residue_ratio 𝒮 c t ϑ _ φ hφ hz hTheta13 hB hW hreg.2.1
  have key := quot_of_size_mul (quot_of_size_coord (w := w) i)
    (quot_of_size_sub (quot_of_size_div hsA hPowLe hNeZero) (quot_of_size_div hsB hPowLe2 hB0))
  refine quot_of_size_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2
