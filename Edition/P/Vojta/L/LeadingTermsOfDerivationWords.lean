/- Reading edition
Expands compositions of linear combinations of derivations after multiplication by a
scalar and proves that the remainder lies in the span of shorter words.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9.HasWeightedLeadingTerm

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem generated_app_succ {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    generated_app u = (u 0 : K →ₗ[ℚ] K) ∘ₗ generated_app fun j => u j.succ := by
  simp only [generated_app, List.ofFn_succ, List.prod_cons]
  rfl

theorem generated_app_empty (u : Fin 0 → Derivation ℚ K K) : generated_app u = LinearMap.id := by
  simp only [generated_app, List.ofFn_zero, List.prod_nil]
  rfl

theorem word_mem_lower_order_span {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : generated_app (v ∘ a) ∈ lowerOrderSpan v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem lower_order_span_mono {m n : ℕ} (h : m ≤ n) : lowerOrderSpan v m ≤ lowerOrderSpan v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem derivation_comp_smul (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem derivation_comp_mem_lower_order_span (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ lowerOrderSpan v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ lowerOrderSpan v (m + 1) := by
  unfold lowerOrderSpan at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : generated_app (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ generated_app (v ∘ a) := by
      rw [generated_app_succ]
      simp [Function.comp_def]
    rw [← h]
    exact word_mem_lower_order_span v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [derivation_comp_smul]
    exact add_mem (Submodule.smul_mem _ _ (lower_order_span_mono v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sum_comp_linear_map {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem linear_map_comp_sum {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem linear_comb_comp_mem_lower_order_span (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ lowerOrderSpan v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ lowerOrderSpan v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sum_comp_linear_map]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (derivation_comp_mem_lower_order_span v b hφ)

def weightedWordSum {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (generated_app (v ∘ a) : K →ₗ[ℚ] K)

theorem weighted_word_sum_succ {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    weightedWordSum v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ generated_app (v ∘ a)) := by
  rw [weightedWordSum, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, generated_app_succ]
  simp [Function.comp_def]

theorem derivation_comb_comp_weighted_sum {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • weightedWordSum v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (generated_app (v ∘ a) : K →ₗ[ℚ] K)) +
        g • weightedWordSum v c := by
  rw [weighted_word_sum_succ, weightedWordSum, Derivation.coe_sum_linearMap, sum_comp_linear_map]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [linear_map_comp_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, derivation_comp_smul]
  module

end ArithmeticCore.V.AbcCriteria.Main9.HasWeightedLeadingTerm

namespace ArithmeticCore.V.AbcCriteria.Main9.HasWeightedLeadingTerm

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem word_sub_leading_mem_lower_order_span (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (generated_app fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • weightedWordSum v c ∈ lowerOrderSpan v m := by
  induction m with
  | zero =>
    convert (lowerOrderSpan v 0).zero_mem
    ext x
    simp [weightedWordSum, generated_app_empty]
  | succ m ih =>
    have h := add_mem (linear_comb_comp_mem_lower_order_span v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (lowerOrderSpan v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (word_mem_lower_order_span v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, derivation_comb_comp_weighted_sum] at h
    have hw : (generated_app fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ generated_app fun j : Fin m => ∑ a, c j.succ a • v a :=
      generated_app_succ _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end ArithmeticCore.V.AbcCriteria.Main9.HasWeightedLeadingTerm

namespace ArithmeticCore.V.AbcCriteria.Main9

theorem weighted_leading_term_expansion : WeightedLeadingTermExpansion := fun _ _ _ _ m v c g => HasWeightedLeadingTerm.word_sub_leading_mem_lower_order_span v m c g

end ArithmeticCore.V.AbcCriteria.Main9
