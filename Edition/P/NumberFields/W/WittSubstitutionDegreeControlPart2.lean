/- Reading edition
Shows that evaluating Witt polynomials of total degree at most e multiplies a nonnegative
filtered degree bound by at most e.
-/

import P.NumberFields.W.WittPolynomialSubstitutionPropertiesPart2
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace DegreeTheory
open AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} {σ : Type}

theorem has_witt_degree_bound_eval_of_degree_le (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittAuxiliary.HasWittDegreeBound Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittAuxiliary.HasWittDegreeBound Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hProdMem : ∀ s : Finset σ, WittAuxiliary.HasWittDegreeBound Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  have hc : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hProdMem a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem weight_intCast_eq_natCast {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => (scaledCoordWeight p n T v : ℤ)) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end DegreeTheory

open DegreeTheory FiltrationTransfer in
theorem compose_weight_bound_holds : ComposeWeightBound := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn hNBound hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F := WittAuxiliary.weightFiltration_monotone _
  have h : ev K dep (composedWittFamily p n K dep Ξ) R ∈
      (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_filtration_of_slot_bound _ hm (fun c => WittAuxiliary.C_mem_weightFiltration _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine iterateFrobenius_coeff_mem (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) l
        (has_witt_degree_bound_eval_of_degree_le hm (fun c => WittAuxiliary.C_mem_weightFiltration _ c) zero_le_one (fun i => ?_) (hNBound l)) (le_refl j)
      simpa using genericWitt_degreeBound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, weighted_sum_eq_indexWeight hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
  rw [weight_intCast_eq_natCast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
