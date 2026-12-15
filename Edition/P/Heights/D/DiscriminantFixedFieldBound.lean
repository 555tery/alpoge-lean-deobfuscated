/- Reading edition
Bounds logarithms of integers by prime factor contributions and builds non-archimedean
absolute values from p-adic embeddings. Combines these with ramification hypotheses to
bound the discriminant of a fixed subfield.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.DiscriminantFixedFieldBound
open Module

theorem sum_log_le_card_mul_of_fiber_bound {ι : Type} [Fintype ι] {P : Finset ℕ} (c : ℕ → ι) {Ω : ℝ} (h0 : 0 ≤ Ω) (h : ∀ p ∈ P, ∀ T ⊆ P, (∀ q ∈ T, c q = c p) → ∑ q ∈ T, Real.log q < Ω) :
    ∑ p ∈ P, Real.log p ≤ Fintype.card ι * Ω := by
  classical
  rw [← Finset.sum_fiberwise P c fun p => Real.log p, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  rcases (P.filter (c · = i)).eq_empty_or_nonempty with e | ⟨p, m⟩
  · rw [e]
    exact h0
  · exact (h p (Finset.mem_filter.1 m).1 _ (Finset.filter_subset _ _) fun q u => (Finset.mem_filter.1 u).2.trans (Finset.mem_filter.1 m).2.symm).le

theorem size2 {n : ℤ} {B : ℕ} (h : ∀ p : ℕ, p.Prime → n.natAbs.factorization p ≤ B) : Real.log |(n : ℝ)| ≤ B * ∑ p ∈ n.natAbs.primeFactors, Real.log p := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.mul_sum]
  exact Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h p (Nat.prime_of_mem_primeFactors m))) (Real.log_natCast_nonneg p)

theorem sum_product_of_injective_placement {F : Type} [Field F] {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (e : F →+* PadicAlgCl q) (h : ‖e p‖ < 1) :
    ∃ v : AbsoluteValue F ℝ, IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹ ∧ ∀ z, v z = ‖e z‖ := by
  have n : ‖e p‖ = ‖(p : ℚ_[q])‖ := by rw [map_natCast, ← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), norm_algebraMap']
  obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq Fact.out hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by rwa [Int.cast_natCast, ← n])))
  exact ⟨(NormedField.toAbsoluteValue _).comp e.injective, fun a b => (congrArg norm (map_add e a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    n.trans Padic.norm_p, fun _ => rfl⟩

local notation "F" => AlgebraicClosure ℚ
theorem exists_fixed_subfield_finrank_le (k : IntermediateField ℚ F) [FiniteDimensional ℚ k] (T : (F ≃+* F) → Prop) : ∃ (k₁ : IntermediateField ℚ F) (_ : NumberField k₁),
    finrank ℚ k₁ ≤ finrank ℚ k ∧ ∀ z, z ∈ k₁ ↔ z ∈ k ∧ ∀ s, T s → s z = z := by
  obtain ⟨k₁, h⟩ : ∃ k₁ : IntermediateField ℚ F, ∀ z, z ∈ k₁ ↔ z ∈ k ∧ ∀ s, T s → s z = z :=
    ⟨k ⊓ (⨅ s : {s // T s}, (s.1 : F →+* F).eqLocusField (.id F)).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q, fun z =>
      IntermediateField.mem_inf.trans (and_congr_right' (Subfield.mem_iInf.trans Subtype.forall))⟩
  have le : k₁ ≤ k := fun z m => ((h z).1 m).1
  have : FiniteDimensional ℚ k₁ := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  exact ⟨k₁, ⟨⟩, IntermediateField.finrank_le_of_le_right le, h⟩

theorem exists_numberField_bot_discr_eq_one : ∃ _ : NumberField (⊥ : IntermediateField ℚ F), NumberField.discr (⊥ : IntermediateField ℚ F) = 1 := by
  have : NumberField (⊥ : IntermediateField ℚ F) := ⟨⟩
  exact ⟨this, (NumberField.discr_eq_discr_of_ringEquiv _ (IntermediateField.botEquiv ℚ F).toRingEquiv).trans NumberField.discr_rat⟩

theorem sq_mul_le_two_mul_cube {a b : ℕ} {S Ω : ℝ} (l : a ≤ b) (h0 : 0 ≤ Ω) (h : S ≤ b * Ω) : (a ^ 2 : ℕ) * S ≤ 2 * b ^ 3 * Ω := by
  have : ((a ^ 2 : ℕ) : ℝ) * (b * Ω) ≤ b ^ 2 * (b * Ω) := by push_cast; gcongr
  have p : (0 : ℝ) ≤ b ^ 3 * Ω := by positivity
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (a ^ 2) : (0 : ℝ) ≤ _)]

theorem reduction_main {I : ℕ → (F ≃+* F) → Prop} (hDiscBound4 : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime → (NumberField.discr K).natAbs.factorization p ≤ finrank ℚ K ^ 2)
    (hRamified : ∀ (L : IntermediateField ℚ F) [NumberField L] (p : ℕ), p.Prime → p ∣ (NumberField.discr L).natAbs → ∃ s, I p s ∧ ¬ ∀ z ∈ L, s z = z)
    (k : IntermediateField ℚ F) [FiniteDimensional ℚ k] {Ω : ℝ} (h0 : 0 ≤ Ω) {T : (F ≃+* F) → Prop}
    (hT : ∀ s (P : Finset ℕ), Ω ≤ ∑ p ∈ P, Real.log p → (∀ p ∈ P, ∃ s', I p s' ∧ ∀ z ∈ k, s' z = s z) → T s) :
    ∃ (k₁ : IntermediateField ℚ F) (_ : NumberField k₁), k₁ ≤ k ∧ (∀ z ∈ k, (∀ s, T s → s z = z) → z ∈ k₁) ∧
      Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω := by
  obtain ⟨k₁, binaryEquiv, le, h⟩ := exists_fixed_subfield_finrank_le k T
  have : NumberField k := ⟨⟩
  choose! s s1 s2 using fun p (m : p ∈ (NumberField.discr k₁).natAbs.primeFactors) => hRamified k₁ p (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)
  refine ⟨k₁, binaryEquiv, fun z m => ((h z).1 m).1, fun z a b => (h z).2 ⟨a, b⟩, (size2 (hDiscBound4 k₁)).trans (sq_mul_le_two_mul_cube le h0 ?_)⟩
  have c := sum_log_le_card_mul_of_fiber_bound (fun p => (s p : F →+* F).comp (algebraMap k F)) h0 fun p m U u e => not_le.1 fun l => s2 p m fun z a =>
    ((h z).1 a).2 _ (hT _ U l fun q r => ⟨s q, s1 q (u r), fun y b => RingHom.congr_fun (e q r) ⟨y, b⟩⟩)
  rwa [NumberField.Embeddings.card] at c

end CanonicalHeights2.P.DiscriminantFixedFieldBound
