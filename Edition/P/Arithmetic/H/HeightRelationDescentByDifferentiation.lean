/- Reading edition
Encodes iterated partial derivatives using integer polynomials with coefficient parameters
and bounds their size to reduce the number of free coordinates using a bounded-height
relation.
-/

module

public import P.Arithmetic.P.PolynomialRelationDescentCriteria
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Core
open StatementData NumberField Height MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace HeightRelationDescentOfCut

def coeffL1_2 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_l1_eq_sum_of_support_subset2 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffL1_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma coeff_l1_add_le {τ : Type} (P Q : MvPolynomial τ ℤ) : coeffL1_2 (P + Q) ≤ coeffL1_2 P + coeffL1_2 Q := by
  classical
  rw [coeff_l1_eq_sum_of_support_subset2 (P + Q) support_add, coeff_l1_eq_sum_of_support_subset2 P Finset.subset_union_left,
    coeff_l1_eq_sum_of_support_subset2 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma coeff_l1_sum_le {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    coeffL1_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1_2 (f i) :=
  Finset.le_sum_of_subadditive coeffL1_2 (by simp [coeffL1_2]) coeff_l1_add_le s f

lemma coeff_l1_monomial_le2 {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : coeffL1_2 (monomial s a) ≤ a.natAbs := by
  classical
  unfold coeffL1_2
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma polynomial_bound_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma bounded_rename25 {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma bounded_zero {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma sum_exponents_mono {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def monomialDerivativeData {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((monomialDerivativeData ℓ d).1 - Finsupp.single i 1, (monomialDerivativeData ℓ d).2 * (monomialDerivativeData ℓ d).1 i)

lemma iterated_pderiv_monomial {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (monomialDerivativeData ℓ d).1 (a * ((monomialDerivativeData ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [monomialDerivativeData]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [monomialDerivativeData, mul_assoc]

lemma monomialDerivativeData_exponent_le {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (monomialDerivativeData ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma monomialDerivativeData_factor_le {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (monomialDerivativeData ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [monomialDerivativeData]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((monomialDerivativeData_exponent_le ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma iterated_pderiv_sum {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def formalIteratedDerivative {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (monomialDerivativeData ℓ m.1).1 ((monomialDerivativeData ℓ m.1).2 : ℤ))

lemma aeval_formalIteratedDerivative {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (formalIteratedDerivative γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, iterated_pderiv_sum, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold formalIteratedDerivative
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [iterated_pderiv_monomial, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma exponent_le_total_degree_of_mem_support5 {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := sum_exponents_mono (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma support_card_le_of_degree_sum_le {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (hIndexWeightEq : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((exponent_le_total_degree_of_mem_support5 hd i).trans hIndexWeightEq)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma formalIteratedDerivative_bounds {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (hIndexWeightEq : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (formalIteratedDerivative γ H₀ ℓ).totalDegree ≤ g + 1 ∧ coeffL1_2 (formalIteratedDerivative γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold formalIteratedDerivative
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (sum_exponents_mono (monomialDerivativeData_exponent_le ℓ m.1)).trans ((le_totalDegree m.2).trans hIndexWeightEq)
  · refine (coeff_l1_sum_le _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (coeff_l1_monomial_le2 _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (monomialDerivativeData_factor_le ℓ fun i => (exponent_le_total_degree_of_mem_support5 m.2 i).trans hIndexWeightEq).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (support_card_le_of_degree_sum_le hIndexWeightEq hT)

def extendParamsAndEraseCoord {σ : Type} [DecidableEq σ] (S : SumProductState σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : SumProductState σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma regular_extendParamsAndEraseCoord {σ F : Type} [Field F] [DecidableEq σ] (S : SumProductState σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : IsRegularSystemAt S.U S.H c) :
    IsRegularSystemAt (extendParamsAndEraseCoord S M j P).U (extendParamsAndEraseCoord S M j P).H (Sum.elim c b : (extendParamsAndEraseCoord S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v hvMem hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => hvMem _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [extendParamsAndEraseCoord, pderiv_rename Sum.inl_injective, aeval_rename, hvMem _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact hvMem _ (hr m)

end HeightRelationDescentOfCut

open HeightRelationDescentOfCut in
theorem height_relation_descent_of_cut : HeightRelationDescentOfCut := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS hApprox r ⟨H₀, hHeightEq, hIndexWeightEq, hHeight, hZeroTerm⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ hApprox.2
    (by simpa [MvPolynomial.map_id] using hHeightEq) hZeroTerm
  have hLengthLe2 : ℓ.length ≤ g := hℓ.trans hIndexWeightEq
  obtain ⟨hQAux, hQAux6⟩ := formalIteratedDerivative_bounds (γ := S.γ) ℓ hIndexWeightEq hT hLengthLe2
  have hgGrowth := hG.1
  have h₀ : g ≤ G^[2] g := hgGrowth.le_growth_iterate 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (hgGrowth.thousand_le_iterate g)
  have hs : g + 1 ≤ G^[3] g := hgGrowth.val_add_le h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := hgGrowth.twice_pow_le hs (hgGrowth.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (hgGrowth.val_prod_le_add hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (hgGrowth.val_add_le (hgGrowth.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : Bounded2 (G' g) (formalIteratedDerivative S.γ H₀ ℓ) :=
    ⟨hQAux.trans hd, hQAux6.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨extendParamsAndEraseCoord S H₀.support j (formalIteratedDerivative S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (support_card_le_of_degree_sum_le hIndexWeightEq hT)) hc
  · intro k
    cases k with
    | inl k => exact polynomial_bound_mono hg (bounded_rename25 Sum.inl_injective (hS.2.1 k))
    | inr m => exact bounded_zero _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [extendParamsAndEraseCoord] using hQ
    · simpa [extendParamsAndEraseCoord, Function.update_of_ne hi] using
        polynomial_bound_mono hg (bounded_rename25 (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact regular_extendParamsAndEraseCoord S H₀.support j _ c _ hApprox.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((extendParamsAndEraseCoord S H₀.support j (formalIteratedDerivative S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [extendParamsAndEraseCoord] using aeval_formalIteratedDerivative H₀ ℓ c
      · simp only [extendParamsAndEraseCoord, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (hHeight m.1)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Core
