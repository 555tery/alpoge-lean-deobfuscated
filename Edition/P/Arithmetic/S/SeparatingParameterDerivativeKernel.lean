/- Reading edition
Shows that xᵖ⁻¹ cannot be canceled by a derivative with respect to a separating parameter
x and that every element with zero derivative is a pth power.
-/

module
public import P.AdditionalResults.C.CartierOperatorKernelExactForms
public import P.Arithmetic.L.LocalDerivativeValuationBounds

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem pow_pred_add_derivative_ne_zero (hx : isSeparatingParameter k x) (h : F) :
    x ^ (p - 1) + derivWithRespectTo k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = derivWithRespectTo k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := cartier_pow_pred_eq_one p hx
  rw [hneg, cartier_deriv_eq_zero p hx] at h1
  exact zero_ne_one h1

theorem exists_pth_power_of_derivative_eq_zero (hx : isSeparatingParameter k x) {f : F} (hf : derivWithRespectTo k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := exists_unique_p_basis_expansion p hx f
  have hD : ∀ i : ℕ, x * derivWithRespectTo k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, deriv_self_of_separating hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have hFrob2 : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * derivWithRespectTo k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, derivation_pow_char_eq_zero p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, hFrob2]
    ring
  rw [hf, mul_zero] at hsum
  have hZeroTerm : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have hCoeffBound := (exists_unique_p_basis_expansion p hx 0).unique hsum hZeroTerm
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun hCoeffBound i
    have hNonzero : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left hNonzero
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end ArithmeticCore.FrobeniusProjectiveFiltration
