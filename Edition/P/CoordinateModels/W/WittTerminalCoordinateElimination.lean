/- Reading edition
Uses iterated Witt operators to obtain a nonzero homogeneous polynomial of no greater
weight whose partial derivatives vanish throughout a chosen coordinate block.
-/

module
public import P.CoordinateModels.W.WeightedWittEliminationIdeals

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem mem_supported_ne_iff : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem pderiv_mem_supported_ne (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [mem_supported_ne_iff] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

theorem pderiv_eq_zero_of_supported_ne (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl

omit [Fact p.Prime] in
theorem dvd_exponent_of_pderiv_eq_zero [CharP K p] (h : pderiv y Q = 0) {a : σ →₀ ℕ} (ha : a ∈ Q.support) : p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · rw [h0]; exact dvd_zero p
  have hle : Finsupp.single y 1 ≤ a := Finsupp.single_le_iff.2 h0
  have hc := coeff_pderiv (i := y) Q (a - Finsupp.single y 1)
  rw [h, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel h0] at hc
  exact (CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc.symm).resolve_left (mem_support_iff.1 ha))
end supported

variable {y : CoordIndex dep} {Q : CoordPolynomial K dep}

theorem D_single_mem_supported_ne_terminal (hy : y.1.2 + 1 = dep y.1.1) (v : CoordIndex dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [diff_single_eq_sum_pderiv]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderiv_mem_supported_ne h u)
  refine supported_mono ?_ (diff_single_X_triangular v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

theorem D_terminal_eq_zero_of_supported_ne (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [diff_single_eq_sum_pderiv]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderiv_eq_zero_of_supported_ne h, mul_zero]
  · rw [(diff_single_X_triangular y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem D_zero_pow_prime_pow_eq_D_single [CharP K p] [Infinite K] (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩ : CoordIndex dep) 1) ^ p ^ i = D p K (Finsupp.single (⟨(l, i), hi⟩ : CoordIndex dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), deriv_single_pow_p_eq_next l i 1 hi]

theorem exists_last_nonzero_iterate {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩

theorem exists_block_pderiv_zero_elimination [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : CoordPolynomial K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ exactWeight p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ derivativeIdeal p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : CoordIndex dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : WittMultiIndex dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : CoordIndex dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, D_zero_pow_prime_pow_eq_D_single y.1.1 h0 y.1.2 y.2]
    exact D_terminal_eq_zero_of_supported_ne hy hs
  obtain ⟨i, hi, hIndexSpec, hz⟩ := exists_last_nonzero_iterate hQ htop
  have hWeightEqInvPow : indexWeight p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (multiIndexWeight_single _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * indexWeight p 1 I ≤ 1 := by
    rw [hWeightEqInvPow, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * indexWeight p 1 I, hIndexSpec, D_pow_mem_exactWeight I i hγ, ?_,
      eliminationSpace_mono hi1 Q (D_pow_mem_eliminationSpace I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (unit_index_weight_nonneg I))
  · clear hi hIndexSpec hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact D_single_mem_supported_ne_terminal hy _ ih
  · refine pderiv_eq_zero_of_slot_diff_eq_zero (p := p) fun v hV => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hV
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← D_zero_pow_prime_pow_eq_D_single y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
