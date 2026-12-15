/- Reading edition
Proves that every polynomial over a number field becomes integral after multiplying by a
nonzero algebraic integer, and uses this to establish the existence of nonzero polynomial
multiples inside a subring.
-/

module
public import P.AbelianHeights.D.DerivationTaylorExpansionTools

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
open NumberField

theorem exists_integral_polynomial_clear_denominators (L : Type) [Field L] [NumberField L] {g : ℕ} (P : MvPolynomial (Fin g) L) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∃ Q : MvPolynomial (Fin g) (𝓞 L),
      MvPolynomial.map (algebraMap (𝓞 L) L) Q = MvPolynomial.C (algebraMap (𝓞 L) L d) * P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) c
    have hbNe : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbL : algebraMap (𝓞 L) L b ≠ 0 := by simpa using hbNe
    refine ⟨b, hbNe, MvPolynomial.monomial s a, ?_⟩
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    field_simp
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, Q₁, hQ₁⟩ := hp
    obtain ⟨d₂, hd₂, Q₂, hQ₂⟩ := hq
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, MvPolynomial.C d₂ * Q₁ + MvPolynomial.C d₁ * Q₂, ?_⟩
    simp only [map_add, map_mul, MvPolynomial.map_C, hQ₁, hQ₂]
    ring

theorem exists_polynomial_multiple_holds : existsPolynomialMultiple := by
  intro L K _ _ _ _ g u R halg hGen hInt r hrR hr
  classical
  let φ : MvPolynomial (Fin g) (𝓞 L) →+* K :=
    (MvPolynomial.aeval u).toRingHom.comp (MvPolynomial.map (algebraMap (𝓞 L) L))
  have hφ : ∀ P, φ P = MvPolynomial.aeval u (MvPolynomial.map (algebraMap (𝓞 L) L) P) := fun _ => rfl
  have hPhiMem : ∀ P, φ P ∈ R := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa [φ] using hInt a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; simpa [φ] using mul_mem hp (hGen i)
  set F := IntermediateField.adjoin L (Set.range u)
  have hFracRepr : ∀ c : K, c ∈ F → ∃ a b : MvPolynomial (Fin g) (𝓞 L), φ b ≠ 0 ∧ c = φ a / φ b := by
    intro c hc
    obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
    obtain ⟨aPoly, rfl⟩ := hx
    obtain ⟨bPoly, rfl⟩ := hy
    by_cases hy0 : MvPolynomial.aeval u bPoly = 0
    · exact ⟨0, 1, by simp, by simp [hy0]⟩
    obtain ⟨d₁, hd₁, Q₁, hQ₁⟩ := exists_integral_polynomial_clear_denominators L aPoly
    obtain ⟨d₂, hd₂, Q₂, hQ₂⟩ := exists_integral_polynomial_clear_denominators L bPoly
    have hd1Ne : algebraMap L K (algebraMap (𝓞 L) L d₁) ≠ 0 := by simpa using hd₁
    have hd2Ne : algebraMap L K (algebraMap (𝓞 L) L d₂) ≠ 0 := by simpa using hd₂
    have e₁ : φ Q₁ = algebraMap L K (algebraMap (𝓞 L) L d₁) * MvPolynomial.aeval u aPoly := by
      rw [hφ, hQ₁, map_mul, MvPolynomial.aeval_C]
    have e₂ : φ Q₂ = algebraMap L K (algebraMap (𝓞 L) L d₂) * MvPolynomial.aeval u bPoly := by
      rw [hφ, hQ₂, map_mul, MvPolynomial.aeval_C]
    refine ⟨MvPolynomial.C d₂ * Q₁, MvPolynomial.C d₁ * Q₂, ?_, ?_⟩
    · rw [map_mul, e₂]
      simpa [φ] using ⟨hd₁, hd₂, hy0⟩
    · rw [map_mul, map_mul, e₁, e₂]
      simp only [φ, RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      field_simp
  have hAlg : IsAlgebraic F (r : K) := Algebra.IsAlgebraic.isAlgebraic (R := F) (r : K)
  have hinv : (r : K)⁻¹ ∈ Algebra.adjoin F {(r : K)} :=
    Subalgebra.inv_mem_of_algebraic (A := Algebra.adjoin F {(r : K)})
      (x := ⟨r, Algebra.self_mem_adjoin_singleton F r⟩) hAlg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hinv
  obtain ⟨q, hq⟩ := hinv
  have hq' : Polynomial.aeval (r : K) q = (r : K)⁻¹ := hq
  choose a b hb hab using fun k => hFracRepr ((q.coeff k : F) : K) (q.coeff k).2
  let B := ∏ k ∈ q.support, b k
  have hBK : φ B = ∏ k ∈ q.support, φ (b k) := map_prod φ _ _
  have hB0 : φ B ≠ 0 := by
    rw [hBK]
    exact Finset.prod_ne_zero_iff.2 fun k _ => hb k
  have hCoeffMem : ∀ k, φ B * ((q.coeff k : F) : K) ∈ R := by
    intro k
    by_cases hk : k ∈ q.support
    · rw [hab k, hBK, ← Finset.mul_prod_erase _ _ hk]
      have hbk := hb k
      have : φ (b k) * (∏ j ∈ q.support.erase k, φ (b j)) * (φ (a k) / φ (b k)) =
          φ (a k) * ∏ j ∈ q.support.erase k, φ (b j) := by
        field_simp
      rw [this, ← map_prod]
      exact mul_mem (hPhiMem _) (hPhiMem _)
    · have : q.coeff k = 0 := by simpa using hk
      simp [this]
  refine ⟨B, fun h => hB0 (by rw [h, map_zero]), ∑ k ∈ q.support, φ B * ((q.coeff k : F) : K) * (r : K) ^ k,
    Subring.sum_mem _ fun k _ => mul_mem (hCoeffMem k) (pow_mem hrR k), ?_⟩
  rw [← hφ]
  have hsum : Polynomial.aeval (r : K) q = ∑ k ∈ q.support, ((q.coeff k : F) : K) * (r : K) ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rfl
  calc φ B = φ B * ((r : K) * (r : K)⁻¹) := by rw [mul_inv_cancel₀ hr, mul_one]
    _ = (r : K) * ∑ k ∈ q.support, φ B * ((q.coeff k : F) : K) * (r : K) ^ k := by
      rw [← hq', hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
