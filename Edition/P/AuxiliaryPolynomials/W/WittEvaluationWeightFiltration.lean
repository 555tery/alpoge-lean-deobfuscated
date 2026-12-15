/- Reading edition
Relates the two slot degrees to total weight and derives support bounds for evaluated
monomials and filtration bounds for normalized Witt coefficients.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChain

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace ArithmeticCore.AuxiliaryPolynomials

theorem weight_int_scale {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem slot_degree_add_eq_weight (p : ℕ) {m : ℕ} (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    slotDegree p b 0 + slotDegree p b 1 = SectorVanishing.wt p b := by
  simp only [slotDegree, SectorVanishing.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem eval_monomial_support_weight_le {u ω : CoordIndex (constantDepth 2 (m + 1)) → ℤ}
    {z : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 2 (m + 1)))}
    (hz : ∀ v : CoordIndex (constantDepth 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittAuxiliary.weightFiltration2 K u).F (ω v))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittAuxiliary.mem_weightFiltration_iff.1 (WittAuxiliary.Filtration2.aeval_mem_of_homogeneous _ (fun r =>
      ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact WittAuxiliary.C_mem_weightFiltration u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem coeff_factor_mem_weight_filtration {ι : Type} {dep : ι → ℕ} (l : ι) {u : CoordIndex dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittAuxiliary.oneUnitWitt p (wittVariables p dep K l).coeff).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (c j) := by
  simp only [WittAuxiliary.oneUnitWitt, wittVariables, WittVector.coeff_mk]
  split_ifs with hIndexEq8 hj
  · subst hIndexEq8
    exact WittAuxiliary.weightFiltration_monotone u hc (WittAuxiliary.weightFiltration2 K u).one
  · exact WittAuxiliary.weightFiltration_monotone u (hle j hj (Nat.pos_of_ne_zero hIndexEq8)) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

end ArithmeticCore.AuxiliaryPolynomials
