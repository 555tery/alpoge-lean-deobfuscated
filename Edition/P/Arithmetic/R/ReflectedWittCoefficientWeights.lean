/- Reading edition
Tracks two auxiliary exponents through monomial substitution and reflection to derive a
weight increase of at most 4ct0 from the shift bound.
-/

module
public import P.Arithmetic.W.WittSeriesShiftAndReflection

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

namespace PolynomialShiftData

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : PolynomialShiftData ι κ c p)
  (K : Type) [Field K]

private def bivariateMonomial3 {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem bivariate_monomial_mul {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    bivariateMonomial3 e i q * bivariateMonomial3 e' i' q' = bivariateMonomial3 (e + e') (i + i') (q * q') := by
  simp only [bivariateMonomial3, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem index_weight_linear_combination {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : WittMultiIndex dep) :
    indexWeight p ω m = a * indexWeight p ω₁ m + b * indexWeight p ω₂ m := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem index_weight_single_one3 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : CoordIndex dep) :
    indexWeight p ω (Finsupp.single v 1) = ω v.1.1 * coordWeight p v := by
  simp [indexWeight, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem index_weight_zero3 {ν : Type} {dep : ν → ℕ} (m : WittMultiIndex dep) :
    indexWeight p (0 : ν → ℝ) m = 0 := by
  simp [indexWeight, Finsupp.weight_apply]

private theorem weight_at_most_mono24 {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem one_mem_weight_at_most_zero18 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Q := 0) (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

private def relationWeight : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def inverseWeight : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def HasWeightedMonomialForm (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (JetCoeffIndex K 2 ι))) (m : WittMultiIndex fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : JetCoeffIndex K 2 ι), F = bivariateMonomial3 e i q ∧
    (e : ℝ) = p * indexWeight p (relationWeight (κ := κ)) m ∧ (i : ℝ) = p * indexWeight p (inverseWeight (κ := κ)) m ∧
      q ∈ weightAtMost p _ K τ (indexWeight p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem one_has_weighted_monomial_form (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    HasWeightedMonomialForm p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [bivariateMonomial3], by simp [indexWeight], by simp [indexWeight], by
    simpa [indexWeight] using one_mem_weight_at_most_zero18 K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem HasWeightedMonomialForm.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : HasWeightedMonomialForm p K τ ω F m) (h' : HasWeightedMonomialForm p K τ ω F' m') :
    HasWeightedMonomialForm p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, hOneLeE4, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', bivariate_monomial_mul .., ?_, ?_, ?_⟩
  · simp only [indexWeight, map_add] at he hOneLeE4 ⊢
    push_cast
    rw [he, hOneLeE4]
    ring
  · simp only [indexWeight, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [indexWeight, map_add] using mul_mem_weightAtMost hq hq'

private theorem substituted_var_has_weighted_form (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittEvalPoly p K (S.ρ b)).coeff 0 ∈ weightAtMost p _ K τ (c * t₀ / p))
    (v : CoordIndex fun _ : ι ⊕ Option κ => 2) :
    HasWeightedMonomialForm p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.seriesSubstitution K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [seriesSubstitution, bivariateMonomial3, wittVariables, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [index_weight_single_one3, relationWeight, hl]
    · simp [index_weight_single_one3, inverseWeight, hl]
    · refine mem_weightAtMost_iff.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), index_weight_single_one3]
      simp only [hl, Sum.elim_inl]
      exact (index_weight_single_one3 (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [seriesSubstitution, bivariateMonomial3, WittVector.teichmuller_coeff_zero]
      · simp [index_weight_single_one3, relationWeight, hl]
      · simp only [index_weight_single_one3, inverseWeight, coordWeight, hl, hj']
        field_simp
        simp
      · simpa [index_weight_single_one3, hl] using one_mem_weight_at_most_zero18 K τ
    · refine Or.inl ?_
      simp only [seriesSubstitution]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittEvalPoly p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [seriesSubstitution, WittVector.teichmuller_coeff_zero, bivariateMonomial3, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [index_weight_single_one3, relationWeight, coordWeight, hl, hj']
        field_simp
        simp
      · simp [index_weight_single_one3, inverseWeight, hl]
      · refine weight_at_most_mono24 K (le_of_eq ?_) (hρ b)
        simp [index_weight_single_one3, coordWeight, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [seriesSubstitution]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem substituted_monomial_has_weighted_form (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittEvalPoly p K (S.ρ b)).coeff 0 ∈ weightAtMost p _ K τ (c * t₀ / p))
    (m : WittMultiIndex fun _ : ι ⊕ Option κ => 2) :
    HasWeightedMonomialForm p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.seriesSubstitution K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using one_has_weighted_monomial_form K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using one_has_weighted_monomial_form K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (substituted_var_has_weighted_form S K τ t₀ hρ v)

private theorem reflected_monomial_weight_bound (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (wittEvalPoly p K S.Δ).coeff 0 ∈ weightAtMost p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (wittEvalPoly p K (S.ρ b)).coeff 0 ∈ weightAtMost p _ K τ (c * t₀ / p))
    (m : WittMultiIndex fun _ : ι ⊕ Option κ => 2)
    (hm₁ : indexWeight p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : indexWeight p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((wittEvalPoly p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.seriesSubstitution K) (monomial m 1)).coeff j)) ∈ weightAtMost p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases substituted_monomial_has_weighted_form S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, bivariateMonomial3, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hjProp
  swap
  · simp
  subst hjProp
  have hJLe6 : (j : ℝ) < p := Nat.cast_lt.2 hj
  have hWeightShift3 := index_weight_linear_combination (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := relationWeight (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [relationWeight]; ring) m
  have hWeightZero3 := index_weight_linear_combination (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := inverseWeight (κ := κ)) (ω₂ := relationWeight (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [relationWeight, inverseWeight]) m
  set y := indexWeight p (relationWeight (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hiLeTwoP : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hiLeTwoP, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine weight_at_most_mono24 K ?_ (mul_mem_weightAtMost hq (pow_mem_weight_le hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub hiLeTwoP]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end PolynomialShiftData

open PolynomialShiftData

theorem reflection_weight_of_shift : ReflectionWeightFromShift := by
  intro hcf hSwap ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.hDeltaDegree2 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.hRhoDegree2 b) ht₀ fun l => (hτ l).2).1
  have h₁ := hSwap ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := hSwap ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (mem_weightAtMost_iff.2 fun a _ => (index_weight_zero3 a).le)
  rw [clearedShiftSum, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (JetCoeffIndex K 2 ι)) =>
      Polynomial.eval ((wittEvalPoly p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        weightAtMost p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have hMon : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMon, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (reflected_monomial_weight_bound S K τ t₀ γ ht₀ hΔ hρ m
    (mem_weightAtMost_iff.1 h₁ m hm) (mem_weightAtMost_iff.1 h₂ m hm) (Finset.mem_range.1 hj))

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
