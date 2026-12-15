/- Reading edition
Combines inverse shear evaluation, linear combinations of derivations and the assumed dual
derivation and shear results to obtain a shear with nonzero derivative.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.Facts

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

lemma lower_indices_eq_indices_le_last (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : lowerIndexFinset z = indicesLe w := by
  apply Finset.ext; intro i
  simp only [lowerIndexFinset, indicesLe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aeval_shear2 {ValuedField : Type} [Field ValuedField] (η : Fin 10 → ValuedField) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (shearInverse2 w c j) = if j < w then η j - (c j : ValuedField) * η w else η j := by
  unfold shearInverse2
  split_ifs <;> simp

lemma add_sum_smul_derivation_apply {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (d0 : Derivation ℚ ValuedField ValuedField) (s : Finset (Fin 10))
    (a : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField) (x : ValuedField) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end CyclicIsogenyBounds.X.Facts

namespace CyclicIsogenyBounds.X

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem shear_with_nonzero_derivative (hMain30 : ShearMakesLeading) (h1b : ShearPreservesBounds) (hDualDeriv2 : DualDerivationsExistUnique) : ShearWithNonzeroDerivative := by
  intro F _ _ z δ ξ m ValuedField _ _ η hG w hw l d hd hex poly hSupportSubset hMonicRelation
  classical
  have hEval := Facts.lower_indices_eq_indices_le_last z w hw
  have hPolyNeZero : poly ≠ 0 := by
    rintro rfl; simp at hMonicRelation
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, hiSpec⟩ := hex
    by_cases hiEq3 : i = w
    · left; rw [← hiEq3]; exact hiSpec
    · right
      refine ⟨i, ?_, hiSpec⟩
      rcases lt_or_gt_of_ne hiEq3 with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, hcEq, hlead⟩ :=
    hMain30 10 w poly hPolyNeZero (hEval ▸ hSupportSubset) ValuedField (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (poly.totalDegree + 1) hcb poly).1]; exact hMonicRelation
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ ValuedField ValuedField := d w + ∑ i ∈ s, (c i : ValuedField) • d i with hD
  have hwz : w.val < z := by omega
  have hDEta : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [Facts.aeval_shear2, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have hAgreeBelow : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, Facts.add_sum_smul_derivation_apply]
    by_cases hjEq4 : j = w
    · subst hjEq4
      rw [hDEta, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have hjLtW : j < w := by
        rcases lt_or_gt_of_ne hjEq4 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [Facts.aeval_shear2, if_pos hjLtW, if_neg hjEq4, map_sub, Derivation.leibniz,
        hDEta, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : ValuedField)) = 0 := by
        have : ((c j : ValuedField)) = algebraMap ℚ ValuedField (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg hjEq4, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjLtW⟩
  have hE : IsDualDerivationOn z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, hAgreeBelow j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := hDualDeriv2 F ValuedField z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have hdEq : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [hdEq, hD, Facts.add_sum_smul_derivation_apply]
  convert hcEq using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end CyclicIsogenyBounds.X
