/- Reading edition
Develops L1 coefficient-norm bounds for integer multivariate polynomials under addition,
negation, monomials, and renaming, bounds evaluations of polynomial codes on variables or
zeros, and constructs a computable enumeration of all size-bounded integer polynomials.
-/

import P.Arithmetic.C.ComputablePolynomialDeterminantCodes

noncomputable section

namespace ArithmeticCore.SearchHeights2.PolyClosureStep

open MvPolynomial V.SchemeSetting2 V.Vojta

def coeffNorm {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffNorm_eq_sum_of_support_subset5 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeffNorm_add_le8 {τ : Type} (P Q : MvPolynomial τ ℤ) : coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  have h1 := coeffNorm_eq_sum_of_support_subset5 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := coeffNorm_eq_sum_of_support_subset5 Q (Finset.subset_union_right (s₁ := P.support))
  rw [coeffNorm_eq_sum_of_support_subset5 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem coeffNorm_neg2 {τ : Type} (P : MvPolynomial τ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm]

theorem coeffNorm_monomial_one {τ : Type} (d : τ →₀ ℕ) : coeffNorm (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [coeffNorm, support_monomial]

theorem coeffNorm_rename {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    coeffNorm (rename f H) = coeffNorm H := by
  classical
  unfold coeffNorm
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem list_map_prod_eq_zero_or_monomial {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (hWitness : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases hWitness i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, hdeg⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hdeg, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem signed_monomial_degree_and_norm_le {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (hWitness : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      coeffNorm ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have hSign : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [hSign]
  rcases list_map_prod_eq_zero_or_monomial v hWitness L with h | ⟨d, hd, hdeg⟩
  · rw [h]; cases b <;> simp [coeffNorm]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, hdeg]
    cases b
    · exact ⟨h1, (coeffNorm_monomial_one d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, coeffNorm_neg2]
      exact ⟨h1, (coeffNorm_monomial_one d).le⟩

theorem bounded_code_val_of_zero_or_X {τ : Type} (c : SearchProcedure2) (v : ℕ → MvPolynomial τ ℤ) (hWitness : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    Bounded2 (SearchHeights2.size c) (c.val v) := by
  have key : ∀ c : SearchProcedure2, (c.val v).totalDegree ≤ SearchHeights2.size c ∧ coeffNorm (c.val v) ≤ SearchHeights2.size c := by
    intro c
    induction c with
    | nil => simp [SearchProcedure2.val, SearchHeights2.size, coeffNorm]
    | cons m c ih =>
      have hv' : SearchProcedure2.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + SearchProcedure2.val v c := by
        simp [SearchProcedure2.val]
      have hs : SearchHeights2.size (m :: c) = m.2.length + 1 + SearchHeights2.size c := by
        simp [SearchHeights2.size]
      obtain ⟨t1, t2⟩ := signed_monomial_degree_and_norm_le v hWitness m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (coeffNorm_add_le8 _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem exists_computable_enum_bounded_polys (hC : SignedPolynomialCorrectness) (hE : REPredClosure) : ∃ l : ℕ → List SearchProcedure2, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, htLower, hTLeOne⟩ := hE.enumeration (β := ℕ)
  obtain ⟨t2, hSq, hPlaceLower⟩ := hE.enumeration (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (hPlaceLower _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := coeffNorm_rename Fin.val_injective H
    unfold coeffNorm at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have hSizeRel : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le hSizeRel,
      (hTLeOne _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end ArithmeticCore.SearchHeights2.PolyClosureStep
