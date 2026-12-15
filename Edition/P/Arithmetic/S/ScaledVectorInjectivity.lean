/- Reading edition
Derives injectivity of normalizer elements paired with scaled vectors up to a global sign,
from first-column injectivity and the fact that equal-length scalar multiples differ by
±1.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

namespace ScaledVectorInjectiveFromFirstColumn

theorem neg_mem_cartan_normalizer {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ cartanNormalizer J) : -g ∈ cartanNormalizer J := by
  simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem scalar_eq_or_neg_of_same_length {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (hWitness : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ hWitness
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end ScaledVectorInjectiveFromFirstColumn

open ScaledVectorInjectiveFromFirstColumn in
theorem scaled_vector_injective_from_first_column : ScaledVectorInjectiveFromFirstColumn := by
  intro hinj p _ hp J hStepError hDetAux4 g hg g' hg' v v' hWitness hlen hAux2 hTenLe2 hq hVEq
  rcases scalar_eq_or_neg_of_same_length hWitness hlen hVEq with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' hAux2).mp hq).symm
    refine Or.inl ⟨(hinj p hp J hStepError hDetAux4 g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at hVEq
    exact (smul_right_injective _ (inv_ne_zero hAux2) hVEq).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq hAux2
    have hng := neg_mem_cartan_normalizer              hg
    refine Or.inr ⟨(hinj p hp J hStepError hDetAux4 (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at hVEq
      have := (smul_right_injective _ (inv_ne_zero hAux2) hVEq)
      rw [this, neg_neg]

end ArithmeticCore.ExtendedVars.RationalPlaces
