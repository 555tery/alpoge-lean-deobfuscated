/- Reading edition
Shows that derivative rows spanning the full coordinate space already span it at orders
below the coordinate count, yielding a nonzero determinant.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.W.WronskianFromConstantIndependence

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9

open ArithmeticCore.V.AbcCriteria.Main9 (generated_app WronskianCriterion2)
open ArithmeticCore.V.AbcCriteria.Main9.WronskianCriterion2 (derivativeRow generated_app_cons_apply)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def derivativeSpanBelow (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (derivativeRow v x '' {p | p.1 < j})

private def DerivativeSpanStable (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, derivativeRow v x ⟨j, a⟩ ∈ derivativeSpanBelow v x j

private theorem derivative_row_mem_span_below (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : derivativeRow v x p ∈ derivativeSpanBelow v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem derivative_span_below_mono (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    derivativeSpanBelow v x j ≤ derivativeSpanBelow v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem deriv_mem_span_below_succ (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ derivativeSpanBelow v x j) :
    (fun l => v b (y l)) ∈ derivativeSpanBelow v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have hRowSucc : (fun l => v b (derivativeRow v x ⟨m, a⟩ l)) = derivativeRow v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [derivativeRow, generated_app_cons_apply]
    rw [hRowSucc]
    exact derivative_row_mem_span_below v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (derivativeSpanBelow v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have hProdBound : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [hProdBound]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (derivative_span_below_mono v x (Nat.le_succ j) hy'))

private theorem derivative_span_stable_succ (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : DerivativeSpanStable v x j) : DerivativeSpanStable v x (j + 1) := by
  intro a
  have hRowSucc : derivativeRow v x ⟨j + 1, a⟩ = fun l => v (a 0) (derivativeRow v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [derivativeRow, generated_app_cons_apply]
  rw [hRowSucc]
  exact deriv_mem_span_below_succ v x (a 0) (h _)

private theorem derivative_span_stable_mono (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : DerivativeSpanStable v x j) (hjk : j ≤ k) : DerivativeSpanStable v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact derivative_span_stable_succ v x ih

private theorem span_succ_le_of_stable (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : DerivativeSpanStable v x j) : derivativeSpanBelow v x (j + 1) ≤ derivativeSpanBelow v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact derivative_row_mem_span_below v x _ hlt
  · exact h a

private theorem span_eq_top_of_stable (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivativeRow v x)) = ⊤) {j : ℕ} (h : DerivativeSpanStable v x j) :
    derivativeSpanBelow v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → derivativeSpanBelow v x k ≤ derivativeSpanBelow v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (span_succ_le_of_stable v x (derivative_span_stable_mono v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (derivative_row_mem_span_below v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem span_eq_top_or_order_le_finrank [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivativeRow v x)) = ⊤) (j : ℕ) :
    derivativeSpanBelow v x j = ⊤ ∨ j ≤ Module.finrank K (derivativeSpanBelow v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : DerivativeSpanStable v x j
    · left
      have hmono := derivative_span_below_mono v x (Nat.le_succ j)
      rw [span_eq_top_of_stable v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : derivativeSpanBelow v x j < derivativeSpanBelow v x (j + 1) := by
        refine lt_of_le_of_ne (derivative_span_below_mono v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact derivative_row_mem_span_below v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem derivative_span_card_eq_top [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (derivativeRow v x)) = ⊤) : derivativeSpanBelow v x (card τ) = ⊤ := by
  rcases span_eq_top_or_order_le_finrank v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (derivativeSpanBelow v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem short_wronskian_of_wronskian : WronskianCriterionStep := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, hDetAux4⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (derivativeRow v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => derivativeRow v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDetAux4))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, hSpan, hli⟩ := exists_linearIndependent K (derivativeRow v x '' {p | p.1 < card τ})
  have hWeightSpan : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, hSpan]
    exact (derivative_span_card_eq_top v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli hWeightSpan)
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ derivativeRow v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => generated_app (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end ArithmeticCore.V.Main7.Main9
