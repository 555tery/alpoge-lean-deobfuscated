/- Reading edition
Establishes basic properties of iterated multi-index derivations, including the zero and
unit cases, preservation of stable subrings, and vanishing on elements whose first or
second derivatives vanish.
-/

module
public import P.AbelianHeights.M.MultiIndexLeibnizRule

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem degree_eq_head_add_tail {g : ℕ} (α : Fin (g + 1) →₀ ℕ) : α.degree = α 0 + α.tail.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp [Finsupp.tail_apply]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem exists_eq_single_one_of_degree_eq_one {g : ℕ} {t : Fin g →₀ ℕ} (ht : t.degree = 1) :
    ∃ j, t = Finsupp.single j 1 := by
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact hTNeZero (Finsupp.ext h)
  have hle : t j ≤ 1 := by
    rw [← ht, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hSingleLe : Finsupp.single j 1 ≤ t := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have hDegZero : (t - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le hSingleLe)
    rw [map_add, Finsupp.degree_single, ht] at this
    omega
  refine ⟨j, ?_⟩
  rw [← add_tsub_cancel_of_le hSingleLe, (Finsupp.degree_eq_zero_iff _).1 hDegZero, add_zero]

theorem iteratedDerivation_zero {g : ℕ} (D : Fin g → Derivation L K K) : iteratedDerivation2 D 0 = 1 := by
  simp [iteratedDerivation2]

theorem derivation_pow_mem_of_stable (R : Subring K) (D : Derivation L K K) (hD : ∀ r ∈ R, D r ∈ R) (n : ℕ) :
    ∀ r ∈ R, ((D : K →ₗ[L] K) ^ n) r ∈ R := by
  induction n with
  | zero => intro r hr; simpa using hr
  | succ n ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ (ih r hr)

theorem iteratedDerivation_mem (R : Subring K) {g : ℕ} (D : Fin g → Derivation L K K)
    (hD : ∀ j, ∀ r ∈ R, D j r ∈ R) (α : Fin g →₀ ℕ) : ∀ r ∈ R, iteratedDerivation2 D α r ∈ R := by
  induction g with
  | zero =>
    intro r hr
    have : α = 0 := Subsingleton.elim _ _
    rw [this, iteratedDerivation_zero]
    exact hr
  | succ g ih =>
    intro r hr
    rw [iteratedDerivation_succ_eq, Module.End.mul_apply]
    exact derivation_pow_mem_of_stable R (D 0) (hD 0) _ _ (ih (fun i => D i.succ) (fun j => hD j.succ) α.tail r hr)

theorem pow_apply_eq_zero_of_deriv_zero (D : Derivation L K K) {x : K} (hx : D x = 0) {n : ℕ} (hn : n ≠ 0) :
    ((D : K →ₗ[L] K) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, hx, map_zero]

theorem iteratedDerivation_eq_zero_of_const {g : ℕ} (D : Fin g → Derivation L K K) {x : K} (hx : ∀ j, D j x = 0)
    {α : Fin g →₀ ℕ} (hα : α ≠ 0) : iteratedDerivation2 D α x = 0 := by
  induction g with
  | zero => exact absurd (Subsingleton.elim α 0) hα
  | succ g ih =>
    rw [iteratedDerivation_succ_eq, Module.End.mul_apply]
    by_cases ht : α.tail = 0
    · rw [ht, iteratedDerivation_zero, Module.End.one_apply]
      refine pow_apply_eq_zero_of_deriv_zero _ (hx 0) fun h0 => hα ?_
      rw [← Finsupp.cons_tail α, h0, ht, Finsupp.cons_zero_zero]
    · rw [ih (fun i => D i.succ) (fun j => hx j.succ) ht, map_zero]

theorem iteratedDerivation_single_one {g : ℕ} (D : Fin g → Derivation L K K) (x : K) (j : Fin g) :
    iteratedDerivation2 D (Finsupp.single j 1) x = D j x := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [← Finsupp.cons_zero_eq_single_zero, iteratedDerivation_succ_eq, Finsupp.cons_zero, Finsupp.tail_cons,
        iteratedDerivation_zero, Module.End.mul_apply, Module.End.one_apply, pow_one, Derivation.coeFn_coe]
    · rw [← Finsupp.cons_zero_single_eq_single_succ, iteratedDerivation_succ_eq, Finsupp.cons_zero, Finsupp.tail_cons,
        pow_zero, one_mul, ih (fun i => D i.succ) j']

theorem iteratedDerivation_eq_zero_of_second_vanish {g : ℕ} (D : Fin g → Derivation L K K) {x : K}
    (hx : ∀ j k, D k (D j x) = 0) {α : Fin g →₀ ℕ} (hα : 2 ≤ α.degree) : iteratedDerivation2 D α x = 0 := by
  induction g with
  | zero =>
    rw [Subsingleton.elim α 0] at hα
    simp at hα
  | succ g ih =>
    rw [iteratedDerivation_succ_eq, Module.End.mul_apply]
    rw [degree_eq_head_add_tail] at hα
    rcases Nat.lt_or_ge α.tail.degree 2 with h | h
    · interval_cases htd : α.tail.degree
      · rw [(Finsupp.degree_eq_zero_iff _).1 htd, iteratedDerivation_zero, Module.End.one_apply]
        obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
        rw [hm, pow_succ, Module.End.mul_apply]
        exact pow_apply_eq_zero_of_deriv_zero _ (hx 0 0) (by omega)
      · obtain ⟨j, hj⟩ := exists_eq_single_one_of_degree_eq_one htd
        rw [hj, iteratedDerivation_single_one]
        exact pow_apply_eq_zero_of_deriv_zero _ (hx j.succ 0) (by omega)
    · rw [ih (fun i => D i.succ) (fun j k => hx j.succ k.succ) h, map_zero]

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
