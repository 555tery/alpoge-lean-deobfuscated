import RationalAbc.Elimination.LevelZeroOriginal
import RationalAbc.Certificates.Ideal

/-!
# Top-coordinate support and iteration of the first derivative

Project 11, P.M82888:15–123. Original mathematics: Alpöge–Anonymous–Claude.
The statements and proof sequence are preserved. The two declarations
w885402 and w197727 are already translated in the imported modules;
the ideal and weight calculus is reused from Certificates.Ideal.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section Supported

variable {σ K : Type} [Field K] {y : σ} {Q : MvPolynomial σ K}

-- Project 11 · P.M82888 · lines 15–24 · w247745
theorem supported_except_iff :
    Q ∈ MvPolynomial.supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [MvPolynomial.mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2
      ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

-- Project 11 · P.M82888 · lines 26–33 · w633687
theorem pderiv_supported_except (h : Q ∈ MvPolynomial.supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ MvPolynomial.supported K {u | u ≠ y} := by
  rw [supported_except_iff] at h ⊢
  intro a ha
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at ha
  have := h _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

-- Project 11 · P.M82888 · lines 35–36 · w046989
theorem pderiv_zero_of_supported_except (h : Q ∈ MvPolynomial.supported K {u | u ≠ y}) :
    pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => MvPolynomial.mem_supported.1 h (Finset.mem_coe.2 hy) rfl

end Supported

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]
  {y : WittCoordIdx dep} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M82888 · lines 51–59 · w961539
theorem first_derivative_supported_except_top
    (hy : y.1.2 + 1 = dep y.1.1) (v : WittCoordIdx dep)
    (h : Q ∈ MvPolynomial.supported K {u | u ≠ y}) :
    wittDerivative p K (Finsupp.single v 1) Q ∈ MvPolynomial.supported K {u | u ≠ y} := by
  rw [first_derivative_partial_sum]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderiv_supported_except h u)
  refine supported_mono ?_ (first_derivative_variable v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

-- Project 11 · P.M82888 · lines 61–72 · w649738
theorem first_derivative_top_zero_of_supported_except
    (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ MvPolynomial.supported K {u | u ≠ y}) :
    wittDerivative p K (Finsupp.single y 1) Q = 0 := by
  rw [first_derivative_partial_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderiv_zero_of_supported_except h, mul_zero]
  · rw [(first_derivative_variable y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

-- Project 11 · P.M82888 · lines 80–88 · w248697
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem exists_last_nonzero_iterate {V : Type} [AddCommGroup V] [Module K V]
    {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ} (hn : (T ^ n) x = 0) :
    ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', Module.End.mul_apply] at hn⟩

-- Project 11 · P.M82888 · lines 90–123 · w612176
theorem eliminate_slot_partials [CharP K p] [Infinite K]
    (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) (hs : Q ∈ MvPolynomial.supported K {u | u ≠ y}) :
    ∃ (R : WittCoordinatePolynomial K dep) (γ' : ℝ),
      R ≠ 0 ∧ R ∈ exactWeight p dep K 1 γ' ∧ γ' ≤ γ ∧
        R ∈ derivativeIdeal p 1 Q ∧ R ∈ MvPolynomial.supported K {u | u ≠ y} ∧
        ∀ v : WittCoordIdx dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : WittMultiIndex dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : WittCoordIdx dep) 1 with hI
  have htop : (wittDerivative p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, first_derivative_level_power y.1.1 h0 y.1.2 y.2]
    exact first_derivative_top_zero_of_supported_except hy hs
  obtain ⟨i, hi, hne, hz⟩ := exists_last_nonzero_iterate hQ htop
  have hweight : indexWeight p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (unitWeight_single _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * indexWeight p 1 I ≤ 1 := by
    rw [hweight, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(wittDerivative p K I ^ i) Q, γ - i * indexWeight p 1 I, hne,
    derivative_pow_exactWeight I i hγ, ?_,
    derivativeIdeal_mono hi1 Q (derivative_pow_mem I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (unitWeight_nonneg I))
  · clear hi hne hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact first_derivative_supported_except_top hy _ ih
  · refine partial_zero_of_first_derivatives_zero (p := p) (fun v hv => ?_) _ _
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← first_derivative_level_power y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end RationalAbcReading.Elimination
