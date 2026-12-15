/- Reading edition
Shows that when the weight-two edge polynomial has trailing degree zero, f equals c·y² +
y·b(x) + g(x), then a translation y ↦ y + d(x) yields the quadratic normal form.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace TrailingZeroCase

theorem monomial_eq_X1_pow_mul (m : Fin 2 →₀ ℕ) (a : ℚ) :
    (monomial m a : BinaryPolynomial2) = X 1 ^ m 1 * Polynomial.aeval (X 0) (Polynomial.monomial (m 0) a) := by
  have hm : m = Finsupp.single 1 (m 1) + Finsupp.single 0 (m 0) :=
    Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul_monomial, mul_one, one_mul, ← hm]

theorem sliceEdge_coeff (f : BinaryPolynomial2) (lam μ : ℚ) (m : Fin 2 →₀ ℕ) (hm : wt lam m = μ) :
    (edgePolynomial f lam μ).coeff (m 0) = f.coeff m := by
  unfold edgePolynomial
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb hSizeEq2
    split_ifs with h
    · exfalso
      apply hSizeEq2
      have hw := (Finset.mem_filter.mp hb).2
      unfold wt at hw hm
      rw [h] at hw
      have h1 : (b 1 : ℚ) = m 1 := by linarith
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h, by exact_mod_cast h1⟩)
    · rfl
  · intro hm'
    split_ifs with h
    · by_contra hc
      exact hm' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hm⟩)
    · rfl

theorem exists_quadratic_in_y_of_trailing_zero (f : BinaryPolynomial2) (lam : ℚ) (htop : IsMaxWeight f lam 2) (hLamBound : 0 < lam)
    (hStepError : (edgePolynomial f lam 2).natTrailingDegree = 0) :
    ∃ (c : ℚ) (b g : Polynomial ℚ), c ≠ 0 ∧
      f = C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g := by
  obtain ⟨hle, m₀, hm₀, hwt⟩ := htop
  have h2 : wt lam (Finsupp.single 1 2) = 2 := by simp [wt]
  have hc : f.coeff (Finsupp.single 1 2) ≠ 0 := by
    have hNonzero : edgePolynomial f lam 2 ≠ 0 := by
      intro h0
      have h := sliceEdge_coeff f lam 2 m₀ hwt
      rw [h0, Polynomial.coeff_zero] at h
      exact (mem_support_iff.mp hm₀) h.symm
    have h := sliceEdge_coeff f lam 2 _ h2
    have hz : (Finsupp.single (1 : Fin 2) 2) 0 = 0 := by simp
    rw [hz] at h
    rcases Polynomial.natTrailingDegree_eq_zero.mp hStepError with h' | h'
    · exact absurd h' hNonzero
    · rwa [h] at h'
  have hsup : ∀ m ∈ f.support, m 1 ≤ 2 ∧ (m 1 = 2 → m 0 = 0) := by
    intro m hm
    have h := hle m hm
    unfold wt at h
    have h0 : (0 : ℚ) ≤ (m 0 : ℚ) * lam := mul_nonneg (Nat.cast_nonneg _) hLamBound.le
    refine ⟨by exact_mod_cast (show (m 1 : ℚ) ≤ 2 by linarith), fun h1 => ?_⟩
    rw [h1] at h
    push_cast at h
    by_contra hNonzero
    have hpos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.pos_of_ne_zero hNonzero
    have := mul_pos hpos hLamBound
    linarith
  refine ⟨f.coeff (Finsupp.single 1 2),
    ∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m),
    ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      Polynomial.monomial (m 0) (f.coeff m), hc, ?_⟩
  have hA : ∑ m ∈ f.support.filter (fun m => m 1 = 1), monomial m (f.coeff m) =
      X 1 * Polynomial.aeval (X 0)
        (∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomial_eq_X1_pow_mul, (Finset.mem_filter.mp hm).2, pow_one]
  have hB : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      monomial m (f.coeff m) = Polynomial.aeval (X 0)
        (∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
          Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomial_eq_X1_pow_mul, (Finset.mem_filter.mp hm).2, pow_zero, one_mul]
  have hC : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => ¬ m 1 = 0),
      monomial m (f.coeff m) = C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
    rw [C_mul_X_pow_eq_monomial]
    refine Finset.sum_eq_single _ (fun m hm hNonzero => ?_) (fun hn => ?_)
    · exfalso
      apply hNonzero
      simp only [Finset.mem_filter] at hm
      obtain ⟨⟨hPowLeS, h1⟩, h0⟩ := hm
      obtain ⟨hHalfBound, hSupportConstraint⟩ := hsup m hPowLeS
      have h12 : m 1 = 2 := by omega
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [hSupportConstraint h12], by simp [h12]⟩)
    · exfalso
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, by simp⟩, by simp⟩)
  conv_lhs => rw [f.as_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun m => m 1 = 1),
    ← Finset.sum_filter_add_sum_filter_not (f.support.filter fun m => ¬ m 1 = 1)
      (fun m => m 1 = 0)]
  rw [hA, hB, hC]
  ring

def translateSecondVar (D : BinaryPolynomial2) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval ![X 0, X 1 + D]

theorem translate_X0 (D : BinaryPolynomial2) : translateSecondVar D (X 0) = X 0 := by simp [translateSecondVar]

theorem translate_X1 (D : BinaryPolynomial2) : translateSecondVar D (X 1) = X 1 + D := by simp [translateSecondVar]

theorem translate_second_var_const (D : BinaryPolynomial2) (r : ℚ) : translateSecondVar D (C r) =
    C r := by simp [translateSecondVar, algebraMap_eq]

theorem translate_univariate_X0 (D : BinaryPolynomial2) (p : Polynomial ℚ) :
    translateSecondVar D (Polynomial.aeval (X 0) p) = Polynomial.aeval (X 0) p := by
  rw [← Polynomial.aeval_algHom_apply, translate_X0]

theorem translate_comp_neg (d : Polynomial ℚ) :
    (translateSecondVar (Polynomial.aeval (X 0) d)).comp (translateSecondVar (Polynomial.aeval (X 0) (-d))) =
      AlgHom.id ℚ BinaryPolynomial2 := by
  refine algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, translate_X0]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, translate_X1, map_add, translate_univariate_X0, map_neg]
    ring

theorem eval_aeval_first_var (z : Fin 2 → ℚ) (p : Polynomial ℚ) :
    eval z (Polynomial.aeval (X 0) p) = p.eval (z 0) := by
  have h := Polynomial.aeval_algHom_apply (aeval z : BinaryPolynomial2 →ₐ[ℚ] ℚ) (X 0) p
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [← coe_aeval_eq_eval]
  exact h.symm

theorem has_quadratic_normal_form_of_quadratic_in_y (c : ℚ) (b g : Polynomial ℚ) (hc : c ≠ 0) :
    HasQuadraticNormalForm (C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g) := by
  set d : Polynomial ℚ := Polynomial.C (2 * c)⁻¹ * (b - Polynomial.C (b.eval 0)) with hd
  have h2 : (2 : Polynomial ℚ) * Polynomial.C c * Polynomial.C (2 * c)⁻¹ = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hc), map_one]
  have hb : b = Polynomial.C (b.eval 0) + 2 * Polynomial.C c * d := by
    rw [hd]
    linear_combination -(b - Polynomial.C (b.eval 0)) * h2
  have hB : Polynomial.aeval (X 0 : BinaryPolynomial2) b =
      C (b.eval 0) + 2 * C c * Polynomial.aeval (X 0) d := by
    conv_lhs => rw [hb]
    simp only [map_add, map_mul, Polynomial.aeval_C, map_ofNat, algebraMap_eq]
  have hdNonneg : d.eval 0 = 0 := by simp [hd]
  let σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 := AlgEquiv.ofAlgHom (translateSecondVar (Polynomial.aeval (X 0) (-d)))
    (translateSecondVar (Polynomial.aeval (X 0) d)) (by simpa using translate_comp_neg (-d)) (translate_comp_neg d)
  have hσ : ∀ p, σ p = translateSecondVar (Polynomial.aeval (X 0) (-d)) p := fun _ => rfl
  refine ⟨σ, c, b.eval 0, g + Polynomial.C c * d ^ 2 - b * d, ?_, ?_⟩
  · simp only [automorphismPointMap, hσ, translate_X0, translate_X1, ev, map_add, eval_X, eval_aeval_first_var]
    simp [hdNonneg]
  · rw [hσ]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, translate_second_var_const, translate_X1, translate_univariate_X0,
      Polynomial.aeval_C, algebraMap_eq]
    rw [hB]
    ring

end TrailingZeroCase

theorem trailing_zero_quadratic_form : TrailingZeroQuadraticForm := by
  intro f lam htop hLamBound hStepError
  obtain ⟨c, b, g, hc, rfl⟩ := TrailingZeroCase.exists_quadratic_in_y_of_trailing_zero f lam htop hLamBound hStepError
  exact TrailingZeroCase.has_quadratic_normal_form_of_quadratic_in_y c b g hc

end ArithmeticCore.Deduction2.BinaryValues2
