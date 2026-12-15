/- Reading edition
Expands compositions of linear combinations of derivations and shows that lower order
terms vanish after weighted evaluation under the stated cancellation hypotheses.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
import P.Vojta.L.LeadingTermsOfDerivationWords
import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app)
open ArithmeticCore.V.AbcCriteria.Main9.HasWeightedLeadingTerm (generated_app_succ generated_app_empty derivation_comp_smul weightedWordSum
  derivation_comb_comp_weighted_sum sum_comp_linear_map)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly (mem_and_val_add mem_and_val_mul val_sum7 val_prod val_zero2 val_neg2)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def derivativesUpTo (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = generated_app (v ∘ a) f}

private def derivativeSubring (k : ℕ) : Subring K := Subring.closure (derivativesUpTo v F k)

private def lowerOrderOperators (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ derivativeSubring v F (m - n), φ = κ • generated_app (v ∘ a)}

private theorem generated_app_cons (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    generated_app (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ generated_app (v ∘ a) := by
  rw [generated_app_succ]
  simp [Function.comp_def]

private theorem derivative_subring_mono {k l : ℕ} (h : k ≤ l) : derivativeSubring v F k ≤ derivativeSubring v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem mem_derivative_subring_zero {f : K} (hf : f ∈ F) : f ∈ derivativeSubring v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [generated_app_empty]; rfl⟩

private theorem deriv_mem_derivative_subring_succ (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ derivativeSubring v F k) :
    v b y ∈ derivativeSubring v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [generated_app_cons]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (derivative_subring_mono v F k.le_succ hx') hy)
      (mul_mem (derivative_subring_mono v F k.le_succ hy') hx)

private theorem compose_mem_lower_order_succ (c : Fin r → K) (hc : ∀ b, c b ∈ derivativeSubring v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ lowerOrderOperators v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ lowerOrderOperators v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sum_comp_linear_map]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, derivation_comp_smul, smul_add,
      smul_smul, smul_smul, ← generated_app_cons]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (derivative_subring_mono v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact deriv_mem_derivative_subring_succ v F b hκ
    · refine mul_mem (derivative_subring_mono v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem sub_leading_mem_lower_order {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (generated_app fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • weightedWordSum v c ∈
      lowerOrderOperators v F m
  | 0, c, _ => by
    convert (lowerOrderOperators v F 0).zero_mem
    ext x
    simp [weightedWordSum, generated_app_empty]
  | m + 1, c, hc => by
    have h1 := compose_mem_lower_order_succ v F (c 0) (fun b => mem_derivative_subring_zero v F (hc 0 b))
      (sub_leading_mem_lower_order hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, derivation_comb_comp_weighted_sum] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (generated_app (v ∘ a) : K →ₗ[ℚ] K)) ∈
          lowerOrderOperators v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (derivative_subring_mono v F (Nat.zero_le _) (mem_derivative_subring_zero v F (hc 0 b)))
        (deriv_mem_derivative_subring_succ v F b (mul_mem (mem_derivative_subring_zero v F hh) ?_))
      exact prod_mem fun j _ => mem_derivative_subring_zero v F (hc _ _)
    have hw : (generated_app fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          generated_app fun j : Fin m => ∑ b, c j.succ b • v b :=
      generated_app_succ _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem leading_operator_apply {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    weightedWordSum v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * generated_app (v ∘ a) x := by
  rw [weightedWordSum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem lower_order_mem_and_weighted_vanish {τ : Type} [Fintype τ] (z : RationalPoint2 K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : derivativeSubring v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, generated_app (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (generated_app (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ lowerOrderOperators v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (derivative_subring_mono v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [mem_and_val_mul z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (generated_app (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (generated_app (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [val_zero2]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [mem_and_val_add z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [val_neg2 z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem weighted_leading_term_formula : LeadingTermLeibnizIdentity := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, generated_app (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : derivativeSubring v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have hFMem5 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [generated_app_empty] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, generated_app (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have hLow4 := lower_order_mem_and_weighted_vanish v F z x y hS (fun n hn => hxA n hn.le) hy
    (sub_leading_mem_lower_order v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have hhMem : h ∈ z.A := hFMem5 h (Set.mem_insert h _)
  have hMemA : ∀ j b, c j b ∈ z.A := fun j b => hFMem5 _ (Or.inr ⟨(j, b), rfl⟩)
  have hA3 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => hMemA _ _
  have hAAux6 : ∀ l, weightedWordSum v c (x l) ∈ z.A := fun l => by
    rw [leading_operator_apply]
    exact sum_mem fun a _ => mul_mem (hA3 a) (hxA m le_rfl a l)
  have hExpansion22 : ∀ l, z.val (weightedWordSum v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (generated_app (v ∘ a) (x l)) := fun l => by
    rw [leading_operator_apply]
    rw [val_sum7 z _ _ fun a _ => mul_mem (hA3 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mem_and_val_mul z (hA3 a) (hxA m le_rfl a l), val_prod z _ _ fun j _ => hMemA _ _]
  have hsplit : ∀ l, (generated_app fun j => ∑ b, c j b • v b) (h * x l) =
      ((generated_app fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • weightedWordSum v c) (x l) +
        h * weightedWordSum v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((generated_app fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((generated_app fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • weightedWordSum v c) (x l)) + ∑ l, y l * (z.val h * z.val (weightedWordSum v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, mem_and_val_add z (hLow4.1 l) (mul_mem hhMem (hAAux6 l)), mem_and_val_mul z hhMem (hAAux6 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (generated_app (v ∘ a) (x l)) := by
        rw [hLow4.2, zero_add]
        simp_rw [hExpansion22, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end ArithmeticCore.V.Main7.Main9
