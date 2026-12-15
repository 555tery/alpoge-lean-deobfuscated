/- Reading edition
Shows that a differential with at most simple poles on a finite set of places can be made
integral there by subtracting a k-linear combination of logarithmic differentials df/f.
-/

module
public import P.AdditionalResults.R.ResidueChangeOfVariableRules

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem valuation_sub_residue_logDerivative_le_one (P : Place2 k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (derivativeWrt k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.uniformizer_spec.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have hJointEqTwo : P.ord2 r = 2 := by
    rw [Place2.ord2, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have hfNeZero : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := derivativeWrt k P.u r with hsDef2
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := valuation_derivative_le P hr0
    rw [hJointEqTwo] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have hDerivEqOneAdd : derivativeWrt k P.u f = 1 + s := by
    rw [hfu, map_add, derivative_self (uniformizer_isSeparating P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (derivativeWrt k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [hDerivEqOneAdd]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := le_exp_neg_one_of_lt_one (P.valuation_sub_ev_lt_one hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact valuation_constant_le_one P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem valuation_const_logDerivative_le_one (P : Place2 k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (derivativeWrt k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (valuation_constant_le_one P a) (valuation_derivative_le_one P hf.le)
theorem exists_logDerivative_approximation {w : F} (hw : IsSeparatingElement k w) (S : Finset (Place2 k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * derivativeWrt k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : Place2 k F → F) (a : Place2 k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (derivativeWrt k w (f Q) / f Q)) * derivativeWrt k P.u w) ≤ 1 := by
  classical
  have hExistsLocalFunction : ∀ Q : Place2 k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f hfVal hfP using hExistsLocalFunction
  have hOffDiagValueOne : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have hWitness := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [hWitness, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have hWitness := hfVal Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.uniformizer_spec.1] at hWitness
    have := congrArg WithZero.log hWitness
    simp at this
  refine ⟨f, fun Q => Q.ev (h * derivativeWrt k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have hEvalProduct : ∀ Q, algebraMap k F (Q.ev (h * derivativeWrt k Q.u w * Q.u)) * (derivativeWrt k w (f Q) / f Q) *
      derivativeWrt k P.u w = algebraMap k F (Q.ev (h * derivativeWrt k Q.u w * Q.u)) *
        (derivativeWrt k P.u (f Q) / f Q) := fun Q => by
    rw [derivative_chain_rule2 (uniformizer_isSeparating P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => hEvalProduct Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (valuation_sub_residue_logDerivative_le_one P (hh P hP) (hfVal P hP))
    (P.1.map_sum_le fun Q hQ => valuation_const_logDerivative_le_one P _
      (hOffDiagValueOne Q P hP (Finset.ne_of_mem_erase hQ).symm))

end FunctionFields
