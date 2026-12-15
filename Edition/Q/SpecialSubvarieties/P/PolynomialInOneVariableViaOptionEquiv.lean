/- Reading edition
Views a multivariate polynomial as a univariate polynomial in a chosen variable through an
option-subtype equivalence, computes its coefficients, and transfers weighted degree,
order and rank-support bounds to those coefficients.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
namespace Elimination
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def splitVariableEquiv (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def exceptionRateNNReal (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (splitVariableEquiv y).toRingEquiv.toRingHom

theorem polyInVar_eq_map (y : σ) (P : MvPolynomial σ k) :
    exceptionRateNNReal y P = (splitVariableEquiv y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl
theorem polyInVar_X_self (y : σ) : exceptionRateNNReal y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [polyInVar_eq_map, splitVariableEquiv, optionEquivLeft_X_none]
theorem polyInVar_X_of_ne {y u : σ} (h : u ≠ y) : exceptionRateNNReal y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [polyInVar_eq_map, splitVariableEquiv, h, optionEquivLeft_X_some]
theorem polyInVar_C (y : σ) (a : k) : exceptionRateNNReal y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [polyInVar_eq_map, splitVariableEquiv, optionEquivLeft_C]
theorem polyInVar_coeff_coeff (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((exceptionRateNNReal y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [polyInVar_eq_map, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases hWitness : v = y
      · rw [hWitness, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, hWitness⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem mem_support_polyInVar_coeff {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((exceptionRateNNReal y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, polyInVar_coeff_coeff] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem polyInVar_coeff_degree_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) (i : ℕ) :
    WeightedDegeneration w (N - i * w y) ((exceptionRateNNReal y P).coeff i) := by
  intro b hb
  have := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at this
  omega
theorem polyInVar_coeff_order_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedOrderAtLeast w s P) (i : ℕ) :
    WeightedOrderAtLeast w (s - i * w y) ((exceptionRateNNReal y P).coeff i) := by
  intro b hb
  have := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at this
  omega
theorem natDegree_polyInVar_mul_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) :
    (exceptionRateNNReal y P).natDegree * w y ≤ N := by
  by_cases h0 : exceptionRateNNReal y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (mem_support_polyInVar_coeff (i := (exceptionRateNNReal y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [weight_add_single] at this
  omega
theorem polyInVar_coeff_supported_lower_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (exceptionRateNNReal y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v hWitness
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 hWitness
  obtain ⟨hby, hbs⟩ := mem_support_polyInVar_coeff hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have hRankLt : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem polyInVar_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : exceptionRateNNReal y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra hNonzero
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 hNonzero, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [polyInVar_coeff_coeff, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem natDegree_polyInVar (y : σ) (P : MvPolynomial σ k) :
    (exceptionRateNNReal y P).natDegree = (splitVariableEquiv y P).natDegree := by
  rw [polyInVar_eq_map]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end Elimination
end WittAuxiliary
