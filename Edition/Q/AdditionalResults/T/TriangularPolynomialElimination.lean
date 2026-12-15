/- Reading edition
Eliminates the highest ranked variable from relatively prime polynomials while retaining
quantitative upper and lower weight bounds under triangular substitutions.
-/

module
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus
public import Q.AdditionalResults.E.EliminationOfOneVariable
public import Q.AdditionalResults.R.ResultantTranslationAndWeightBounds
public import Q.AdditionalResults.E.EliminationWeightSumEstimate

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace Elimination

theorem exponent_le_univariate_natDegree {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (exceptionRateNNReal y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [polyInVar_coeff_coeff, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem univariate_triangular_eq_taylor {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : IsSplitGadget rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    exceptionRateNNReal y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((exceptionRateNNReal y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have hYNotMemLower : y ∉ {v | rk v < l} := by simp [hy]
  have hTauFixesConstants : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((exceptionRateNNReal y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (exceptionRateNNReal y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hTauFixesConstants, polyInVar_C]
    · intro u
      by_cases huy : (u : σ) = y
      · have hTauXY : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, hTauXY, polyInVar_X_self, polyInVar_of_supported    hYNotMemLower hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have hTauXSupported : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (hWitness : rk v < rk (u : σ)) => (lt_trans hWitness hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [polyInVar_X_of_ne huy, polyInVar_of_supported hYNotMemLower hTauXSupported]
  have := congrArg (fun f => f P') this
  simpa using this

end Elimination

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : WeightedDegeneration w N P) (hQDegeneration : WeightedDegeneration w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ WeightedDegeneration w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, IsSplitGadget rk τ → WeightedOrderAtLeast w s (τ P) → WeightedOrderAtLeast w s (τ Q) → WeightedOrderAtLeast w s' (τ R) := by
  classical
  have hSupported2 : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        WeightedDegeneration w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, IsSplitGadget rk τ → WeightedOrderAtLeast w s (τ P) → WeightedOrderAtLeast w s (τ Q) → WeightedOrderAtLeast w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply hSupported2
    refine supported_mono ?_ hPl
    intro v hWitness
    simp only [Set.mem_ofPred_eq] at hWitness ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (Elimination.exceptionRateNNReal y P).natDegree = 0
  · apply hSupported2
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := Elimination.exponent_le_univariate_natDegree u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := Elimination.natDegree_polyInVar_mul_le (y := y) hPN
  have hElimY := Elimination.natDegree_polyInVar_mul_le (y := y) hQDegeneration
  set F := Elimination.exceptionRateNNReal y P with hF
  set G := Elimination.exceptionRateNNReal y Q with hG
  have hsum := Elimination.weight_sum_pos_and_degree_bound (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (Elimination.splitVariableEquiv (k := k) y P) (Elimination.splitVariableEquiv y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (Elimination.splitVariableEquiv y).symm h1)
        (by simpa using map_dvd (Elimination.splitVariableEquiv y).symm h2)
      simpa using hu.map (Elimination.splitVariableEquiv y)
    have hP' : Elimination.splitVariableEquiv (k := k) y P ≠ 0 :=
      fun h => hP ((Elimination.splitVariableEquiv y).injective (h.trans (map_zero _).symm))
    have hElimRelation := Elimination.resultant_ne_zero_of_isRelPrime hP' hrel
    have hResultantEq : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (Elimination.splitVariableEquiv y P)
            (Elimination.splitVariableEquiv y Q)) := by
      rw [hF, hG, Elimination.natDegree_polyInVar, Elimination.natDegree_polyInVar, Elimination.polyInVar_eq_map,
          Elimination.polyInVar_eq_map,
        Polynomial.resultant_map_map]
      rfl
    rw [hResultantEq]
    intro h0
    apply hElimRelation
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact Elimination.resultant_mem_subring (supported k {v | rk v < l}).toSubring
      (fun i => Elimination.polyInVar_coeff_supported_lower_rank hrk hy hPl i) (fun i =>
          Elimination.polyInVar_coeff_supported_lower_rank hrk hy hQl i) _ _
  ·
    exact Elimination.resultant_weighted_degree_le (fun i => (Elimination.polyInVar_coeff_degree_bound hPN i).mono (Nat.sub_le _ _))
      (fun i => (Elimination.polyInVar_coeff_degree_bound hQDegeneration i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ hTauF hTauG
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (Elimination.exceptionRateNNReal y (τ P)) (Elimination.exceptionRateNNReal y
            (τ Q)) F.natDegree G.natDegree := by
      rw [Elimination.univariate_triangular_eq_taylor hrk hy hτ hPl, Elimination.univariate_triangular_eq_taylor hrk hy hτ hQl,
          Elimination.resultant_taylor_eq _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact Elimination.resultant_weight_ge_sum (fun i => Elimination.polyInVar_coeff_order_bound hTauF i) (fun i =>
        Elimination.polyInVar_coeff_order_bound hTauG i) _ _

end WittAuxiliary
