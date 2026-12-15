/- Reading edition
Shows elementary derivative operators preserve the subalgebra avoiding a last-slot
variable, act there as derivation-type maps, agree with partial differentiation on that
variable, and have p-th powers equal to such partial derivatives.
-/

module
public import P.CoordinateModels.S.SingleVariablePolynomialSplitting

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : CoordIndex dep}

theorem derivation_single_mul (x : CoordIndex dep) (Q R : CoordPolynomial K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [diff_single_eq_sum_pderiv x (Q * R), diff_single_eq_sum_pderiv x Q, diff_single_eq_sum_pderiv x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem deriv_X_mem_avoiding (hy : y.1.2 + 1 = dep y.1.1) (x u : CoordIndex dep) :
    D p K (Finsupp.single x 1) (X u) ∈ IsAdapted K y := by
  refine supported_mono ?_ (diff_single_X_triangular x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem deriv_mem_avoiding (hy : y.1.2 + 1 = dep y.1.1) (x : CoordIndex dep) {a : CoordPolynomial K dep} (ha : a ∈ IsAdapted K y) :
    D p K (Finsupp.single x 1) a ∈ IsAdapted K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact deriv_X_mem_avoiding hy x u
  | algebraMap c =>
    rw [diff_single_eq_sum_pderiv]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [derivation_single_mul]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem deriv_last_eq_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : CoordPolynomial K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [diff_single_eq_sum_pderiv, Finset.sum_eq_single y, (diff_single_X_triangular y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(diff_single_X_triangular y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (CoordPolynomial K dep)) : Polynomial (IsAdapted K y) →+ Polynomial (IsAdapted K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply2 (E : Module.End K (CoordPolynomial K dep)) (f : Polynomial (IsAdapted K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conj_iterate (E : Module.End K (CoordPolynomial K dep)) (i : ℕ) (Q : CoordPolynomial K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conj_apply2, fromPoly_toPoly, pow_succ', Module.End.mul_apply]

theorem conj_isSplitGadget (hy : y.1.2 + 1 = dep y.1.1) (x : CoordIndex dep) : IsSplitGadget (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conj_apply2, conj_apply2, conj_apply2, map_mul, derivation_single_mul, map_add, map_mul, map_mul,
        toPoly_fromPoly, toPoly_fromPoly]
  const a := ⟨⟨_, deriv_mem_avoiding hy x a.2⟩, by rw [conj_apply2, fromPoly_C]; exact toPoly_coe ⟨_, deriv_mem_avoiding hy x a.2⟩⟩
  var := ⟨⟨_, deriv_X_mem_avoiding hy x y⟩, by rw [conj_apply2, fromPoly_X]; exact toPoly_coe ⟨_, deriv_X_mem_avoiding hy x y⟩⟩

theorem deriv_pow_mem_exactWeight {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K dep} (h : Q ∈ exactWeight p dep K ω γ)
    (I : WittMultiIndex dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ exactWeight p dep K ω (γ - i * indexWeight p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact diff_mem_weight_eq I ih

omit [Fintype ι] [DecidableEq ι] in
theorem coordWeight_last_slot (hy : y.1.2 + 1 = dep y.1.1) : coordWeight p y = 1 := by
  rw [coordWeight, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem indexWeight_of_scaled_degree {ω : ι → ℝ} {I J : WittMultiIndex dep} {k : ℕ} (h : slotDegree p J = k • slotDegree p I) :
    indexWeight p ω J = k * indexWeight p ω I := by
  rw [indexWeight_eq_sum, indexWeight_eq_sum, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem deriv_pow_mem_ideal_span (I : WittMultiIndex dep) (i : ℕ) {c : ℝ} (h : i * indexWeight p 1 I ≤ c) (Q : CoordPolynomial K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : WittMultiIndex dep, indexWeight p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := deriv_pow_mem_span_scaled (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJMem, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (indexWeight_of_scaled_degree hJMem).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hRenamed => exact add_mem hE hRenamed
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem exists_deriv_pow_eq_pderiv [CharP K p] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : CoordIndex dep, coordWeight p x * p = 1 ∧ ∀ Q : CoordPolynomial K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [deriv_single_pow_p_eq_next l j 1 hj]
    exact deriv_last_eq_pderiv hy Q

end AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
