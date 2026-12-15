/- Reading edition
Uses filtrations with signed degree weights and level weights to show that frame
substitution preserves total slot degree and cannot increase level weight.
-/

import P.AuxiliaryPolynomials.W.WittEvaluationWeightFiltration
import P.CoordinateModels.W.WittAdditionPullbackVariables

namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem variable_coeff_mem_level_filtration (g : ℕ → ℤ) {u : CoordIndex (constantDepth 2 (m + 1)) → ℤ}
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (wittVariables p (constantDepth 2 (m + 1)) K l).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (g j) := by
  rw [AdditionPullback.wittVariables_coeff (dep := constantDepth 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert WittAuxiliary.X_mem_weightFiltration (R := K) u (AdditionPullback.mkCoord l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (AdditionPullback.mkCoord l j (Nat.lt_succ_of_le hj))).symm

private theorem action_coeff_mem_scaled_filtration [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : CoordIndex (constantDepth 2 (m + 1))) :
    (WittAuxiliary.act2 B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈
        (WittAuxiliary.weightFiltration2 K u).F (u v) := by
  rw [hu v]
  exact WittAuxiliary.HasWittDegreeBound.act2 (fun c => WittAuxiliary.C_mem_weightFiltration u c) B'
    (fun l j hj => variable_coeff_mem_level_filtration (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem action_coeff_mem_level_filtration [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ)
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : CoordIndex (constantDepth 2 (m + 1))) :
    (WittAuxiliary.act2 B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈
        (WittAuxiliary.weightFiltration2 K u).F (u v) := by
  have h := WittAuxiliary.WittFilteredShifted.act2 (S := CoordPolynomial K (constantDepth 2 (m + 1))) (γ :=
      0) (WittAuxiliary.weightFiltration_monotone u)
    (fun c => WittAuxiliary.C_mem_weightFiltration u c) B'
    (fun l j hj => by simpa only [zero_add] using
      variable_coeff_mem_level_filtration          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem linearChangeWeights : FrameSubstitutionWeightBounds := by
  intro p _ K _ _ m B' a b hb
  have hle (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    eval_monomial_support_weight_le (action_coeff_mem_scaled_filtration B' u γ hu) a b hb
  have hLePos := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have hLeNeg := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittAuxiliary.weight_nat_cast (w := fun v : CoordIndex (constantDepth 2 (m + 1)) => p ^ v.1.2),
    WittAuxiliary.weight_nat_cast (w := fun v : CoordIndex (constantDepth 2 (m + 1)) => p ^ v.1.2)] at hLePos
  rw [weight_int_scale, weight_int_scale] at hLeNeg
  refine ⟨?_, ?_⟩
  · rw [slot_degree_add_eq_weight, slot_degree_add_eq_weight, SectorVanishing.wt, SectorVanishing.wt]
    omega
  · have hu (v : CoordIndex (constantDepth 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := eval_monomial_support_weight_le (action_coeff_mem_level_filtration B' _ hu) a b hb
    rwa [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast, Nat.cast_le] at h

end ArithmeticCore.AuxiliaryPolynomials
