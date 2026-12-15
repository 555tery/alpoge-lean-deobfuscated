/- Reading edition
Reverses the distinguished variable’s exponents in a polynomial relation to bound the
inverse of a germ element whose nonzero value survives specialization.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)

private def reverseNoneExponent2 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def reciprocalPolynomial {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (reverseNoneExponent2 N m) (P.coeff m)

private theorem reverse_none_exponent_apply_none {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    reverseNoneExponent2 N m none = N - m none := by
  classical
  simp [reverseNoneExponent2, Finsupp.update_apply]

private theorem reverse_none_exponent_injective_on {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : reverseNoneExponent2 N m = reverseNoneExponent2 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [reverse_none_exponent_apply_none] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [reverseNoneExponent2, Finsupp.update_apply] using this

private theorem reverse_exponent_sum_le {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((reverseNoneExponent2 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [reverse_none_exponent_apply_none]
  simp only [reverseNoneExponent2, Finsupp.some_update_none]
  omega

private theorem reverse_monomial_eval_inv_mul_pow {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((reverseNoneExponent2 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [reverse_none_exponent_apply_none]
  simp only [reverseNoneExponent2, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem aeval_reciprocal_inv_mul_pow {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (reciprocalPolynomial N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [reciprocalPolynomial, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    reverse_monomial_eval_inv_mul_pow f hf y m ((ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.exponent_le_total_degree_of_mem_support8 P hm none).trans hP)]

private theorem coeff_reciprocal_reverse_exponent {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (reciprocalPolynomial N P).coeff (reverseNoneExponent2 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.exponent_le_total_degree_of_mem_support8 P hm' none).trans hP
  rw [reciprocalPolynomial, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hMNe
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => hMNe (reverse_none_exponent_injective_on (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem reciprocal_polynomial_ne_zero {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : reciprocalPolynomial N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := coeff_reciprocal_reverse_exponent P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem two_mul_size_le_size_succ (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := two_le_size3 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem small_reciprocal_polynomial {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : Small2 X (size L) P) : Small2 X (size (L + 1)) (reciprocalPolynomial (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((reverse_exponent_sum_le _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := two_mul_size_le_size_succ L
    omega
  · refine (ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_sum_le _ _).trans ?_
    simp only [ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]
    exact hP.2.trans (Nat.pow_le_pow_right hX (size_mono10 (Nat.le_succ L)))

theorem weighted_inverse_of_val_ne_zero : WeightedInverseClosure := by
  intro F _ 𝒢 X L f hX hf hTarget
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      small_mono10 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (size_pos _).ne') (small_X2 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (hTarget h0), reciprocalPolynomial (size L) P, reciprocal_polynomial_ne_zero hPs.1 hP0,
      small_reciprocal_polynomial hX hPs, ?_⟩
    have := aeval_reciprocal_inv_mul_pow f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end ArithmeticCore.V.AtlasAssembly
