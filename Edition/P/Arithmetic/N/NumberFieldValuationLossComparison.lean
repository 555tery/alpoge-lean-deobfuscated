/- Reading edition
Uses the augmented form evaluation identity to show that every contributing valuation
detects a denominator or polynomial zero, bounding normalized loss by the polynomial
logarithmic radical.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField IsDedekindDomain

namespace ValuationLossLePolynomialLogRadical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem cast_augmented_eval_eq_pow_mul_aeval (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) :
    ((ArithmeticCore.Gadget.evalBinaryForm (augmentedHomogenization2 g) a b : 𝓞 F) : F) =
      (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rw [aeval_eq_sum_range, Finset.mul_sum]
  simp only [ArithmeticCore.Gadget.evalBinaryForm, augmentedHomogenization2, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [hk, Nat.add_sub_cancel_left, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem valuation_coe_eq_intValuation (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    v.valuation F (x : F) = v.intValuation x :=
  v.valuation_of_algebraMap x

theorem valuation_loss_imp_pole_or_zero (g : (𝓞 F)[X]) (a b : 𝓞 F) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (ArithmeticCore.Gadget.evalBinaryForm (augmentedHomogenization2 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)) :
    1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1 := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  rcases lt_or_ge (v.intValuation b) (v.intValuation a) with hlt | hle
  · left
    by_contra hn
    rw [not_lt] at hn
    have hmul : v.valuation F (a : F) = v.valuation F ((a : F) / b) * v.valuation F (b : F) := by
      rw [← map_mul, div_mul_cancel₀ _ hb']
    rw [valuation_coe_eq_intValuation, valuation_coe_eq_intValuation] at hmul
    exact absurd (hmul ▸ mul_le_of_le_one_left' hn) (not_le.2 hlt)
  · right
    rw [max_eq_right hle] at h
    by_contra hn
    rw [not_lt] at hn
    have key := congrArg (v.valuation F) (cast_augmented_eval_eq_pow_mul_aeval g a b hb)
    rw [map_mul, map_pow, valuation_coe_eq_intValuation, valuation_coe_eq_intValuation] at key
    exact absurd (key ▸ le_mul_of_one_le_right' hn) (not_le.2 h)

theorem finite_pole_or_zero_places (g : (𝓞 F)[X]) (x : F) (hg : aeval x g ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (aeval x g)⁻¹)).subset ?_
  rintro v (hWitness | hWitness)
  · exact Or.inl hWitness
  · right
    show 1 < v.valuation F (aeval x g)⁻¹
    by_contra hn
    rw [not_lt] at hn
    have h1 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    have h2 : v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ < 1 :=
      calc v.valuation F (aeval x g) * v.valuation F (aeval x g)⁻¹ ≤ v.valuation F (aeval x g) * 1 := by
            gcongr
        _ < 1 := by rw [mul_one]; exact hWitness
    rw [h1] at h2
    exact lt_irrefl 1 h2

end ValuationLossLePolynomialLogRadical

open ValuationLossLePolynomialLogRadical in
theorem valuation_loss_le_poly_log_radical : ValuationLossLePolynomialLogRadical := by
  intro F _ _ g a b hb hg
  unfold ArithmeticCore.Gadget.normalizedValuationLoss polynomialLogRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set Q : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | 1 < v.valuation F ((a : F) / b) ∨ v.valuation F (aeval ((a : F) / b) g) < 1}
  set P : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.intValuation (ArithmeticCore.Gadget.evalBinaryForm (augmentedHomogenization2 g) a b) <
      max (v.intValuation a) (v.intValuation b) ^ (g.natDegree + 1)}
  have hQ : Q.Finite := finite_pole_or_zero_places g _ hg
  have hPQ : P ⊆ Q := fun v hWitness => valuation_loss_imp_pole_or_zero g a b hb v hWitness
  have hP : P.Finite := hQ.subset hPQ
  show ∑ᶠ v ∈ P, Real.log (Ideal.absNorm v.asIdeal) ≤ ∑ᶠ v ∈ Q, Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => hQ.mem_toFinset.2 (hPQ (hP.mem_toFinset.1 hWitness)))
    fun v _ _ => Real.log_natCast_nonneg _

end ArithmeticCore.PolynomialValues2
