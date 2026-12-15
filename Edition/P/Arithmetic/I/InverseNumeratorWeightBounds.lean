/- Reading edition
Defines a weight filtration on jet polynomials and proves weight bounds for the
coefficients of the inverse numerator of a Witt vector whose coefficients satisfy scaled
weight estimates.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

def inverseWeightFiltration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WittAuxiliary.Filtration2 (JetCoeffIndex K n ι) where
  F x := (weightAtMost p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : JetCoeffIndex K n ι) ∈ weightAtMost p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weightAtMost p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weightAtMost ha hb

theorem inverse_numerator_degree_bound2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WittAuxiliary.HasWittDegreeBound Φ 1 m D) : WittAuxiliary.HasWittDegreeBound Φ ((n : ℤ) - 1) m (wittInverseNumerator n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittAuxiliary.HasWittDegreeBound Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittAuxiliary.HasWittDegreeBound.teichmuller2 h0
  have hs : WittAuxiliary.HasWittDegreeBound Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.neg2
  have hneg : WittAuxiliary.HasWittDegreeBound Φ 0 m (-1 : WittVector p S) := (WittAuxiliary.HasWittDegreeBound.one2 (Φ := Φ) (m := m)).neg2
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eq2 (by omega)

theorem inverse_numerator_weight_bounds : HasInverseNumeratorWeightBounds := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have hRescaled : WittAuxiliary.HasWittDegreeBound (inverseWeightFiltration p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weightAtMost p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := inverse_numerator_degree_bound2 n hRescaled
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (wittInverseNumerator n D).coeff j ∈
      weightAtMost p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.neg2 j (by omega)
    change (-wittInverseNumerator n D).coeff j ∈
      weightAtMost p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end ArithmeticCore.UniformSelection.IsSplitGadget
