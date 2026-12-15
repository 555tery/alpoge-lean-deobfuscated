/- Reading edition
Counts bounded elements paired with nonvanishing frame derivatives and bounds the
algebraic sizes of coordinate ratios, inverses, logarithmic derivatives, and their
determinants.
-/

module
public import P.Consequences.F.FrameLogJacobianExpansions
public import P.Consequences.P.PolynomialDetectingExceptionalTuples
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
open Module MvPolynomial ArithmeticCore.V.Vojta LocalDerivativeReduction CoordinateHeightReduction.ExceptionalPolynomialBox

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GenericFrame o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem bounded_mono2 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 m P) (h : m ≤ m') :
    Bounded2 m' P :=
  (polynomial_bound_properties2 σ σ m m' P 0).1 h hP

private theorem algOfSize_mono2 {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : AlgOfSize2 m y x) : AlgOfSize2 m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono2 hb h, he⟩

private theorem algOfSize_zero {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize2 m y 0 :=
  ⟨X none, X_ne_zero _, bounded_mono2 ((polynomial_bound_properties2 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem card_sum_le_of_dataOfSize (hΦ : Φ.DataAndLawsOfSize g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem n_le_of_dataOfSize (hΦ : Φ.DataAndLawsOfSize g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra hNonzero
    rw [if_neg hNonzero] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem alg_of_size_deriv_combined_parameter (hΦ : Φ.DataAndLawsOfSize g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    AlgOfSize2 m (combinedParameters c U ξ T) (Φ.D i (combinedParameters c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (combinedParameters c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact algOfSize_zero _ (by have := hΦ.2.1; omega)
  | inr t => exact algOfSize_mono2 hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem quot_of_size_ratio_and_initial_label {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : QuotOfSize2 m ξ (ξ l / ξ b) ∧ QuotOfSize2 m ξ (shiftedChartRatio ξ b β l) := by
  have hX : ∀ i, Bounded2 m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    bounded_mono2 ((polynomial_bound_properties2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have hSqLe : Bounded2 m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    bounded_mono2 ((polynomial_bound_properties2 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((polynomial_bound_properties2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((polynomial_bound_properties2 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : QuotOfSize2 m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold shiftedChartRatio
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, hSqLe, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem pow_bound_le_iterate_three (hG : Good G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with hADef
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have h6 : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact h6.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.iterate_growth_le_tower (i := 2) (j := 3) (by norm_num) le_rfl

private def specializedUnivariate {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem eval_specialized_univariate {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specializedUnivariate v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold specializedUnivariate
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem specialized_univariate_ne_zero {σ : Type} {v : σ → K} (hWitness : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specializedUnivariate v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hWitness.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold specializedUnivariate
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem nat_degree_specialized_univariate_le {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : Bounded2 e H) : (specializedUnivariate v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((polynomial_bound_properties2 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev AdmissiblePathPair (g : ℕ) (Φ : ω.GenericFrame o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // AlgOfSize2 g (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem finite_and_card_admissible_path_pair (hG : Good G) (hΦ : Φ.DataAndLawsOfSize g c U T) :
    Finite (AdmissiblePathPair g Φ c U T) ∧ Nat.card (AdmissiblePathPair g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (polynomialBox (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ Bounded2 g H
  let F : Finset K := S.biUnion fun H => (specializedUnivariate (combinedParameters c U ξ T) H).roots.toFinset
  have hmem : ∀ β : AdmissiblePathPair g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_polynomial_box_of_bounded hErrorBound, hHNonneg, hErrorBound⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialized_univariate_ne_zero hΦ.2.2.2.2.1 hHNonneg), Polynomial.IsRoot,
      eval_specialized_univariate]
    exact hHNonneg2
  let f : AdmissiblePathPair g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (AdmissiblePathPair g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (nat_degree_specialized_univariate_le _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := card_sum_le_of_dataOfSize hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (polynomial_box_card_le.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (AdmissiblePathPair g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (n_le_of_dataOfSize hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := pow_bound_le_iterate_three hG g

theorem alg_of_size_algebra_map_parameter (hΦ : Φ.DataAndLawsOfSize g c U T) (j : γ) :
    AlgOfSize2 g (combinedParameters c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => hHNonneg (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (polynomial_bound_properties2 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (combinedParameters c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hHNonneg2, map_zero]

theorem algOfSize_coord (hΦ : Φ.DataAndLawsOfSize g c U T) (l : Fin (r + 1)) :
    AlgOfSize2 g (combinedParameters c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem algOfSize_ratio_and_label (hL : Size2.BoxEstimates G) (hG : Good G) (hΦ : Φ.DataAndLawsOfSize g c U T)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (ξ l / ξ b) ∧
      AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (shiftedChartRatio ξ b β l) := by
  obtain ⟨-, hResult2, -⟩ := hL
  let E : IndependentParameterField := { K := K, τ := U ⊕ T, y := combinedParameters c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, AlgOfSize2 (G g) E.y (ξ l) := fun l => algOfSize_mono2 (hG.le_growth_iterate 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.add_two_le_growth g; omega
  obtain ⟨hqLower, hTwoLe7⟩ := quot_of_size_ratio_and_initial_label hb β l h2
  exact ⟨(hResult2 E (G g) (Fin (r + 1))).1 ξ _ hw hqLower, (hResult2 E (G g) (Fin (r + 1))).1 ξ _ hw hTwoLe7⟩

theorem alg_of_size_inv_and_log_deriv (hL : Size2.BoxEstimates G) (hG : Good G) (hΦ : Φ.DataAndLawsOfSize g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : AlgOfSize2 m (combinedParameters c U ξ T) u) (i : Fin Φ.n) :
    AlgOfSize2 (G^[3] m) (combinedParameters c U ξ T) u⁻¹ ∧ AlgOfSize2 (G^[3] m) (combinedParameters c U ξ T) (Φ.D i u / u) := by
  haveI := rat_scalar_tower_of_char_zero (k := k) (K := K)
  obtain ⟨hMAux8, -, -, -, -, -, -, hDerivationAux, -⟩ := hL
  let E : IndependentParameterField := { K := K, τ := U ⊕ T, y := combinedParameters c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (card_sum_le_of_dataOfSize hΦ).trans hm
  have hinv : AlgOfSize2 (G m) E.y u⁻¹ := (hMAux8 E m u u hu hu).2.2.2.1
  have hD : AlgOfSize2 (G m) E.y (Φ.D i u) :=
    hDerivationAux E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, alg_of_size_deriv_combined_parameter hΦ i hm⟩ hu
  have hq : AlgOfSize2 (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (hMAux8 E (G m) _ _ hD hinv).2.1
  exact ⟨algOfSize_mono2 (hG.iterate_growth_le_tower (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    algOfSize_mono2 (hG.iterate_growth_le_tower (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem alg_of_size_log_jacobian6 (hL : Size2.BoxEstimates G) (hG : Good G) (hΦ : Φ.DataAndLawsOfSize g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, AlgOfSize2 m (combinedParameters c U ξ T) (y i)) :
    AlgOfSize2 (G^[5] m) (combinedParameters c U ξ T) (frameLogJacobian4 Φ y) := by
  have hEntryBound : ∀ a t, AlgOfSize2 (G^[3] m) (combinedParameters c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (alg_of_size_inv_and_log_deriv hL hG hΦ hm (hy a) t).2
  obtain ⟨-, hResult2, -⟩ := hL
  let E : IndependentParameterField := { K := K, τ := U ⊕ T, y := combinedParameters c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((n_le_of_dataOfSize hΦ).trans hm).trans (hG.le_growth_iterate 3 m)
  have h := (hResult2 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => hEntryBound a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact algOfSize_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) h

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound
