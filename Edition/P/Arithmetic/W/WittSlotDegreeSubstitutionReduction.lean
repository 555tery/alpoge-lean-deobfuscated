/- Reading edition
Shows that twice the total Witt slot degree is bounded by the index and combines weighted
span laws with the Witt filtration criterion.
-/

import P.Arithmetic.W.WittSubstitutionIndexInequality
import P.Arithmetic.S.SelectedWittSlotDegreeBound
import P.Arithmetic.R.RescaledWittCoefficientBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)
open WittGroundRelation

private theorem sum_slotDegree_eq_weight2 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : WittMultiIndex fun _ : ι => m + 1) :
    ∑ l, slotDegree p I l = Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twice_sum_slot_degree_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) : 2 * ∑ k, slotDegree p I k ≤ index p m Γ I := by
  rw [sum_slotDegree_eq_weight2, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem specialization_bound_of_filtration : DirectionalMonomialCoeffReduction := by
  intro hSL hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [ev_monomial_coeff_eq_specialization ρ x v A I' I]
  refine specialise_mem_iSup_weight_mul ρ x v A _ _ _ fun d hd => ⟨⟨index_le hSub hΓ ρ x v A I' I d hd,
    aux_weight_le_sum_slotDegree hSub ρ x v A I' I d hd⟩, coeff_mem_coord_filtration hSL hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := index_le hSub hΓ ρ x v A I' I d hd
  have h2 := aux_weight_le_sum_slotDegree hSub ρ x v A I' I d hd
  have h3 := twice_sum_slot_degree_le_index (p := p) hΓ I
  have h4 := twice_sum_slot_degree_le_index (p := p) hΓ I'
  rw [sum_slotDegree_eq_weight2] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => slotDegree p I a)
  have h6 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI h6
  generalize k * p ^ m = C at h6 ⊢
  omega

end ArithmeticCore.FixedDegree2
