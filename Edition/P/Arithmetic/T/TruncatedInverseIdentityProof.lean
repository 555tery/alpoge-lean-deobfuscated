/- Reading edition
Proves that multiplying a Witt vector by its inverse numerator agrees with a power of its
Teichmüller part below level n, since the remainder has zero constant coefficient and its
n-th power vanishes there.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open WittAuxiliary ArithmeticCore.UniformSelection.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem sub_coeff_eq_of_vanishing {n : ℕ} (a x : WittVector p S) (hx : WittVanishing.Z n x) {j : ℕ} (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem pow_vanishes_of_coeff_zero [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) : WittVanishing.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact WittVanishing.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem mul_inverseNumerator (n : ℕ) (D : WittVector p S) :
    D * wittInverseNumerator n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : wittInverseNumerator n D = ∑ k ∈ Finset.range n, (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold wittInverseNumerator
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0))) (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end ArithmeticCore.UniformSelection.IsSplitGadget

open ArithmeticCore.UniformSelection.IsSplitGadget in
theorem ArithmeticCore.UniformSelection.IsSplitGadget.truncated_inverse_identity :
    ArithmeticCore.UniformSelection.IsSplitGadget.HasTruncatedInverseIdentity := by
  intro p _ S _ _ n D j hj
  rw [mul_inverseNumerator, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine sub_coeff_eq_of_vanishing _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using WittAuxiliary.WittVanishing.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i)) (pow_vanishes_of_coeff_zero hE n)
