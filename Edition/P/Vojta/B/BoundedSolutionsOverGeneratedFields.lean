/- Reading edition
Combines algebraic independence and Cramer quotient bounds to replace solutions of
polynomial linear systems over a generated field by solutions of bounded algebraic size.
-/

module
public import P.Vojta.S.SplitVariablePolynomialSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2.SpanBounds
open MvPolynomial

variable {G : ℕ → ℕ}

theorem add_two_sq_le_growth3 (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem self_le_growth (hG : Good G) (b : ℕ) : b ≤ G b := by
  nlinarith [add_two_sq_le_growth3 hG b]

theorem self_le_growth_iterate6 (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_le_growth hG _)

theorem growth_iterate_mono_in_count (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact self_le_growth_iterate6 hG k _

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  let ⟨H, hPolyNeZero8, hPolyBound18, hH⟩ := hx
  ⟨H, hPolyNeZero8, bounded_mono91 h hPolyBound18, hH⟩

theorem is_algebraic_adjoin_of_alg_of_size9 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hPolyNeZero8, -, hH⟩ := hx
  refine not_not.mp fun h => hPolyNeZero8 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem not_independent_option_of_algebraic {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem exists_independent_parameter_sets {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, hPos29⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, hIndexJ⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have hAlgBasis := AlgebraicIndependent.matroid_isBasis_iff.mp hPos29
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp hIndexJ
  refine ⟨Y₂, J, hAlgBasis.2.1, hJ'.2.1, hAlgBasis.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hIndexJ]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (hAlgBasis.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem mem_span_of_intermediate_field_le {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem exists_bounded_generated_solution (hG : Good G) (hIndepSections : QuotientClosure G) (hLinearSolve : BoundedLinearSystemSolution G)
    (E : IndependentParameterField) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, AlgOfSize2 g E.y (c i)) (hgLeE : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, Bounded2 e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (hRelation44 : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ AlgOfSize2 (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let c1_2 : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) c1_2
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval c1_2 _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have hRealization : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [aeval_sumAlgEquiv_map]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let errorRate : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (errorRate j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, hRealization, errorRate]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, errorRate, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ AlgOfSize2 (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (hIndepSections E e γ).1 c _ (fun l => alg_of_size_mono2 hgLeE (hc l))
      ⟨_, 1, bounded_coeff_sum_alg_equiv6 (hR k b) m, bounded_mono91 (Nat.zero_le _) bounded_one,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', hMatched3⟩ := hLinearSolve E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (self_le_growth hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (hRelation44 p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← hMatched3 (b, m)]
  simp [mul_comm]

end ArithmeticCore.V.Vojta.Size2.SpanBounds
