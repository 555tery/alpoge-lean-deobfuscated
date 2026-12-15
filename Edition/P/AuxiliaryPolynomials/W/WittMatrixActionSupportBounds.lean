/- Reading edition
Uses weight filtrations to show that matrix substitution on Witt monomials preserves total
slot degree and does not increase logarithmic weight in characteristic p.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2

open MvPolynomial

noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section FrameSubstitutionWeightBounds
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

omit [Fact p.Prime] in
private theorem wittVariables_coeff4 (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (wittVariables p (constantDepth 2 (m + 1)) K l).coeff j = X ⟨(l, j), Nat.lt_succ_of_le hj⟩ := by
  simp [wittVariables, constantDepth, hj]

omit [Fact p.Prime] in
private theorem wittVariables_mem_filtration (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) γ m (wittVariables p (constantDepth 2 (m +
        1)) K l) := fun j hj => by
  rw [wittVariables_coeff4 p K m l hj]
  convert WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

omit [Fact p.Prime] in
private theorem wittVar_log_weight_bound (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ)
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (l : Fin 2) :
    WittAuxiliary.WittFilteredShifted (WittAuxiliary.weightFiltration2 K u) 0 m (wittVariables p (constantDepth 2 (m +
        1)) K l) := fun j hj => by
  rw [wittVariables_coeff4 p K m l hj, zero_add]
  convert WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(l, j), Nat.lt_succ_of_le hj⟩ using 2
  exact (hu ⟨(l, j), Nat.lt_succ_of_le hj⟩).symm

private theorem action_support_weight_le (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ)
    (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)),
      (WittAuxiliary.act2 B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈
          (WittAuxiliary.weightFiltration2 K u).F (u v))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (wittMatrixSubstitution p K m B' (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight u a :=
  WittAuxiliary.mem_weightFiltration_iff.1 (WittAuxiliary.Filtration2.aeval_mem_of_homogeneous _ (fun c =>
      WittAuxiliary.C_mem_weightFiltration u c) u _ _ _ (fun v _ => hu v)
    fun c hc => by rw [Finset.mem_singleton.1 (support_monomial_subset hc)])

private theorem action_coeff_mem_log_filtration [CharP K p] (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ) (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2)
    (v : CoordIndex (constantDepth 2 (m + 1))) :
    (WittAuxiliary.act2 B' (wittVariables p (constantDepth 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈
        (WittAuxiliary.weightFiltration2 K u).F (u v) := by
  have h := WittAuxiliary.WittFilteredShifted.act2 (S := CoordPolynomial K (constantDepth 2 (m + 1)))
      (WittAuxiliary.weightFiltration_monotone u) (fun c => WittAuxiliary.C_mem_weightFiltration u c) B'
    (wittVar_log_weight_bound p K m u hu) v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

omit [Fact p.Prime] in
private theorem sum_slotDegrees_eq_weight (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    slotDegree p b 0 + slotDegree p b 1 = Finsupp.weight (fun v : CoordIndex (constantDepth 2 (m + 1)) => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem weight_neg_eq_neg_weight2 {σ : Type*} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

end FrameSubstitutionWeightBounds

theorem linearChangeWeights : FrameSubstitutionWeightBounds := by
  intro p _ K _ _ m B' a b hb
  have hle (u : CoordIndex (constantDepth 2 (m + 1)) → ℤ) (γ : ℤ) (hu : ∀ v : CoordIndex (constantDepth 2 (m + 1)),
      u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    action_support_weight_le p K m B' u (fun v => by
      have h := WittAuxiliary.HasWittDegreeBound.act2 (fun c => WittAuxiliary.C_mem_weightFiltration u c) B'
          (wittVariables_mem_filtration p K m u γ hu) v.1.1 v.1.2
        (Nat.lt_succ_iff.mp v.2)
      rwa [← hu] at h) a b hb
  have hLePos := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have hCompare2 := hle (fun v => -((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [WittAuxiliary.weight_nat_cast (w := fun v : CoordIndex (constantDepth 2 (m + 1)) => p ^ v.1.2),
    WittAuxiliary.weight_nat_cast (w := fun v : CoordIndex (constantDepth 2 (m + 1)) => p ^ v.1.2)] at hLePos
  rw [weight_neg_eq_neg_weight2, weight_neg_eq_neg_weight2] at hCompare2
  refine ⟨?_, ?_⟩
  · rw [sum_slotDegrees_eq_weight, sum_slotDegrees_eq_weight]
    omega
  · have hu (v : CoordIndex (constantDepth 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := action_support_weight_le p K m B' _ (action_coeff_mem_log_filtration p K m B' _ hu) a b hb
    rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast, Nat.cast_le] at h
    exact h

end ArithmeticCore.AuxiliaryPolynomials
