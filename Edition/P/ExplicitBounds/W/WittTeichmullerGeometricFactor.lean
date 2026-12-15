/- Reading edition
Constructs a geometric sum whose product with a Witt vector agrees after truncation with a
Teichmüller power in characteristic p, and bounds its filtration degree.
-/

import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

noncomputable section

namespace ArithBounds

open AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback (truncate_eq_iff_coeff)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def teichmullerGeometricFactor (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

theorem mul_teichmuller_geometric_factor (n : ℕ) (D : WittVector p S) :
    D * teichmullerGeometricFactor n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
    (WittVector.teichmuller p (D.coeff 0)) n
  have e : teichmullerGeometricFactor n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
        WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]; ring
  rw [e]
  linear_combination (-1 : WittVector p S) * h

private theorem neg_teichmuller_remainder_coeff_zero (D : WittVector p S) :
    (-(D - WittVector.teichmuller p (D.coeff 0))).coeff 0 = 0 := by
  change WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
  rw [map_neg, map_sub]
  change -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]

private theorem pow_coeff_eq_zero_of_lt2 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0)
    {n j : ℕ} (hj : j < n) : (E ^ n).coeff j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact WittAuxiliary.WittVanishing.Z.mul (fun i hi => ih hi) (fun i hi => by rwa [Nat.lt_one_iff.1 hi]) j hj

theorem truncate_mul_geometric_factor [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * teichmullerGeometricFactor n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) = 0 := by
    rw [← map_zero (WittVector.truncate n)]
    exact truncate_eq_iff_coeff.2 fun j hj => by
      rw [WittVector.zero_coeff]
      exact pow_coeff_eq_zero_of_lt2 (neg_teichmuller_remainder_coeff_zero D) hj
  rw [mul_teichmuller_geometric_factor, map_sub, hz, sub_zero]

theorem coeff_mul_geometric_factor [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ} (hj : j < n) :
    (D * teichmullerGeometricFactor n D).coeff j = (WittVector.teichmuller p (D.coeff 0) ^ n).coeff j :=
  truncate_eq_iff_coeff.1 (truncate_mul_geometric_factor n D) j hj

theorem map_teichmuller_geometric_factor {S' : Type} [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (teichmullerGeometricFactor n D) = teichmullerGeometricFactor n (WittVector.map f D) := by
  simp only [teichmullerGeometricFactor, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
    WittVector.map_teichmuller, WittVector.map_coeff]

theorem truncate_geometric_factor_congr {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (teichmullerGeometricFactor n D) = WittVector.truncate m (teichmullerGeometricFactor n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := truncate_eq_iff_coeff.1 h 0 hm
  simp only [teichmullerGeometricFactor, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem geometric_factor_witt_degree_bound {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittAuxiliary.HasWittDegreeBound Φ 1 m D) : WittAuxiliary.HasWittDegreeBound Φ ((n :
        ℤ) - 1) m (teichmullerGeometricFactor n D) := by
  have ht : WittAuxiliary.HasWittDegreeBound Φ 1 m (WittVector.teichmuller p (D.coeff 0)) :=
    WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa using hD 0 (Nat.zero_le _))
  have hs : WittAuxiliary.HasWittDegreeBound Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.neg2
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  exact (((WittAuxiliary.HasWittDegreeBound.one2.neg2.pow k).mul (ht.pow (n - 1 - k))).mul (hs.pow k)).of_eq2 (by omega)

end ArithBounds
