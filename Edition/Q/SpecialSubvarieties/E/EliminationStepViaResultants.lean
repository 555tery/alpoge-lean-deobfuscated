/- Reading edition
Relates variable isolation to Taylor shifts under triangular substitutions. Combines
resultant estimates to eliminate the top-rank variable from two coprime polynomials,
producing a nonzero lower-rank polynomial with controlled weighted degree and order.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations
public import Q.SpecialSubvarieties.P.PolynomialInOneVariableViaOptionEquiv
public import Q.SpecialSubvarieties.R.ResultantWeightedOrderBounds
public import Q.SpecialSubvarieties.R.ResultantOrderSumArithmetic

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace Elimination

theorem exponent_le_univariate_natDegree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (exceptionRateNNReal y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := polyInVar_coeff_coeff y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem univariate_triangular_eq_taylor {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : IsSplitGadget rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    exceptionRateNNReal y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((exceptionRateNNReal y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have hyNotMem : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hWitness, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [polyInVar_X_self, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, polyInVar_X_self, polyInVar_of_supported hyNotMem hr]
    · have hRankLt3 : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hWitness) fun h => hvy (hrk (h.trans hy.symm))
      have hTauMem : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr hRankLt3
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans hRankLt3) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [polyInVar_of_supported hyNotMem hTauMem, polyInVar_X_of_ne hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, polyInVar_C]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end Elimination

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : WeightedDegeneration w N P) (hQDegen : WeightedDegeneration w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ WeightedDegeneration w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, IsSplitGadget rk τ → WeightedOrderAtLeast w s (τ P) → WeightedOrderAtLeast w s (τ Q) → WeightedOrderAtLeast w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (hWitness : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp hWitness) (h v) : rk v < l)) hPl)
  have hm : 0 < (Elimination.exceptionRateNNReal y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v hWitness
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 hWitness
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl hWitness)) fun hRankLt3 => ?_
    have h1 := Elimination.exponent_le_univariate_natDegree y ha
    rw [h0, ← hrk (hRankLt3.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (Elimination.exceptionRateNNReal y P) (Elimination.exceptionRateNNReal y Q) ≠ 0 := by
    have e : Polynomial.resultant (Elimination.exceptionRateNNReal y P) (Elimination.exceptionRateNNReal y Q) =
        rename Subtype.val (Polynomial.resultant (Elimination.splitVariableEquiv (k := k) y P) (Elimination.splitVariableEquiv y Q)) := by
      simp only [Elimination.natDegree_polyInVar]
      rw [Elimination.polyInVar_eq_map y P, Elimination.polyInVar_eq_map y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (Elimination.splitVariableEquiv (k := k) y P) (Elimination.splitVariableEquiv y Q) := fun d hdP hdDvdQ => by
      have h1 := map_dvd (Elimination.splitVariableEquiv (k := k) y).symm hdP
      have h2 := map_dvd (Elimination.splitVariableEquiv (k := k) y).symm hdDvdQ
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (Elimination.splitVariableEquiv (k := k) y)
    have hf : Elimination.splitVariableEquiv (k := k) y P ≠ 0 := fun h => hP ((Elimination.splitVariableEquiv y).injective (by simp [h]))
    rw [e]
    exact fun h => Elimination.resultant_ne_zero_of_isRelPrime hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have hDegreeSum : ((Elimination.exceptionRateNNReal y P).natDegree + (Elimination.exceptionRateNNReal y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := Elimination.natDegree_polyInVar_mul_le (y := y) hPN
    have h2 := Elimination.natDegree_polyInVar_mul_le (y := y) hQDegen
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := Elimination.weight_sum_pos_and_degree_bound (by omega) (hw y) hs hM hDegreeSum
  refine ⟨_, _, _, hR, Elimination.resultant_mem_subring (supported k {v | rk v < l}).toSubring
    (Elimination.polyInVar_coeff_supported_lower_rank hrk hy hPl) (Elimination.polyInVar_coeff_supported_lower_rank hrk hy hQl) _ _,
    Elimination.resultant_weighted_degree_le (fun i => (Elimination.polyInVar_coeff_degree_bound hPN i).mono (Nat.sub_le _ _))
      (fun i => (Elimination.polyInVar_coeff_degree_bound hQDegen i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ hTauLeft hTauRight
  have e : τ (Polynomial.resultant (Elimination.exceptionRateNNReal y P) (Elimination.exceptionRateNNReal y Q)) = Polynomial.resultant
      (Elimination.exceptionRateNNReal y (τ P)) (Elimination.exceptionRateNNReal y (τ Q)) (Elimination.exceptionRateNNReal y P).natDegree (Elimination.exceptionRateNNReal y Q).natDegree := by
    rw [Elimination.univariate_triangular_eq_taylor hrk hy hτ hPl, Elimination.univariate_triangular_eq_taylor hrk hy hτ hQl,
      Elimination.resultant_taylor_eq _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact Elimination.resultant_weight_ge_sum (fun i => Elimination.polyInVar_coeff_order_bound hTauLeft i) (fun i => Elimination.polyInVar_coeff_order_bound hTauRight i) _ _
end WittAuxiliary
