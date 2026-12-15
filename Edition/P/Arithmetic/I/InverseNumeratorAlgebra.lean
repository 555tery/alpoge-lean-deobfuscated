/- Reading edition
Establishes an alternating geometric sum factorisation, the resulting identity D times its
inverse numerator equals a Teichmüller power minus a remainder power, the truncated
version, and a degree bound for inverse numerators.
-/

import P.Arithmetic.W.WittInverseNumeratorSeries
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem mul_alternating_geom_sum {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem mul_inverse_numerator_eq_sub_pow {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittInverseNumerator n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := mul_alternating_geom_sum (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h

theorem neg_teichmuller_remainder_pow_coeff {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittAuxiliary.WittVanishing.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hPowZ : ∀ m : ℕ, WittAuxiliary.WittVanishing.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittAuxiliary.WittVanishing.Z.mul ih h1
  exact hPowZ n j hj

theorem truncate_mul_inverse_numerator {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittInverseNumerator n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact neg_teichmuller_remainder_pow_coeff n D hj
  rw [mul_inverse_numerator_eq_sub_pow, map_sub, hz, map_zero, sub_zero]

theorem inverse_numerator_degree_bound {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittAuxiliary.HasWittDegreeBound Φ 1 m D) : WittAuxiliary.HasWittDegreeBound Φ ((n : ℤ) - 1) m (wittInverseNumerator n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittAuxiliary.HasWittDegreeBound Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
      WittAuxiliary.HasWittDegreeBound.teichmuller2 h0
  have hs : WittAuxiliary.HasWittDegreeBound Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.neg2
  have hneg : WittAuxiliary.HasWittDegreeBound Φ 0 m (-1 : WittVector p S) := (WittAuxiliary.HasWittDegreeBound.one2 (Φ :=
      Φ) (m := m)).neg2
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eq2 (by omega)

end Inverse

end ArithmeticCore.UniformSelection.IsSplitGadget
