/- Reading edition
Bounds the valuation cost of extracting polynomial coefficients, derives an asymptotic
bound under integral degeneration and shows that tensoring preserves such degenerations.
-/

module

public import P.Auxiliary.A.AsymptoticPadicTensorBounds
import P.Auxiliary.W.WeightedValuationBoundsByAmplification
import P.Auxiliary.T.TensorDegenerationByInterpolation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def coefficientTensor (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (polynomialLocalApply A t x).coeff k

private theorem coefficient_tensor_apply (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    coefficientTensor A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [coefficientTensor, polynomialLocalApply, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem coefficient_tensor_val_le (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (mkLabeled (coefficientTensor A k t) y) ≤ F.val (mkLabeled t y) + F.g y * Real.log (N + 1) := by
  have hGLogNonneg : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.g_nonneg2 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.preservesRelation2 _ y fun u => hV.elim u, F.preservesRelation2 t y fun u => hV.elim u]
    simpa using hGLogNonneg
  by_cases h0 : coefficientTensor A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg2 _) hGLogNonneg
  have hsum : coefficientTensor A k t = ∑ j : Fin (N + 1), (TensorDegeneration.lagrangeBasis j).coeff k •
      localApply (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (TensorDegeneration.branchSpace j)) t := funext fun x => by
    have hNatDegreeLt : (polynomialLocalApply A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [coefficientTensor, TensorDegeneration.coeff_eq_sum_lagrange_evals _ hNatDegreeLt, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (TensorDegeneration.eval_polynomial_local_apply (fun v a b =>
        (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.val_sum_le_log_card _ y (s := F.val (mkLabeled t y)) (fun j _ =>
      F.upper_companion ((RatRestricts.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (hGPos3 : 0 < G)
include hG hGPos3

private theorem PadicDecompBound.coefficient_tensor_preserves_decomposition_bound (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : PadicDecompBound F ℓ G y T r) :
    PadicDecompBound F ℓ G y (coefficientTensor A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map hGPos3 (PlanarValuation.coefficientTensor A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.of_integer_linear_combination _ (coefficient_tensor_apply A k t)) fun t => ?_).mono hGPos3 (by simp)
  · simp only [coefficient_tensor_apply, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (coefficient_tensor_val_le A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem PadicDecompBound.asymptotic_cost_le_of_degeneration {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA :
    IntDegeneratesWith A e S T) (h0 : S ≠ 0)
    (h : PadicDecompBound F ℓ G y T r) : asymptoticValuation F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine le_of_mul_le_mul_add_log (C := G) (n := D) fun n _ => PadicDecompBound.mul_asymptotic_cost_le hGPos3 ?_ h0
  have hn := (h.scale2 hGPos3 n).coefficient_tensor_preserves_decomposition_bound hG hGPos3 (fun v (a : Fin n →
      X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.scale2 n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG hGPos3 in
theorem IntDegeneratesWith.tensor_right {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IntDegeneratesWith A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, IntDegeneratesWith B e (tensor2 S U) (tensor2 T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, degeneration_iff_factorization.2 fun x => ?_⟩
  obtain ⟨q, hq, hQEval⟩ := degeneration_iff_factorization.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [hQEval, tensor2]⟩
  rw [← mul_assoc, ← hq, polynomialLocalApply, polynomialLocalApply, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, hSndNe⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [hSndNe]), zero_mul]
  · simp [tensor2, mul_assoc]

end AuxiliaryTheory.PlanarValuation
