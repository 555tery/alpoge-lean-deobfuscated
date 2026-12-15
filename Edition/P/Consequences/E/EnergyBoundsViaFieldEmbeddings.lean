/- Reading edition
Assembles an energy bound using degree comparison under number field embeddings,
preservation of exceptional tuples and a height estimate for subtraction by one.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.N.NumberFieldValuationDomination
public import P.Consequences.D.DescentToGeneratedNumberField

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset Real NumberField IsDedekindDomain Module ArithmeticCore.V.Vojta Height

private lemma finrank_le_of_field_embedding {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma exceptional_map_embedding {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : Exceptional2 e t) : Exceptional2 e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma affine_height_sub_one_le {K : Type} [Field K] [NumberField K] (x : K) : affineHeight2 (x - 1) ≤
    affineHeight2 x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold affineHeight2
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem energy_bound_of_field_estimates : DiscriminantToValuationReduction := by
  intro additional_joint_input_proof G quadratic_budget_ineq r k g ε hkLeG2 hLogEq hEpsilonBound3 K _ _ hK S
      s u T hT hs hu hS hSqrtBound hTScale hErrorBound3
  obtain ⟨K', _, _, φ, v, hWitness, hgen⟩ := exists_generating_tuple_embedding K (k + 1) (Fin.cons s u)
  have hNz2 : φ (v 0) = s := by simpa using hWitness 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using hWitness j.succ
  obtain ⟨hHeight3, Q, hQProp, hZeroTerm, hunit⟩ := exists_factor_of_surjective K K' φ S
  have hDegBound : finrank ℚ K' ≤ finrank ℚ K := finrank_le_of_field_embedding φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← hNz2, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have hNotDisc : ¬ Exceptional2 (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply hErrorBound3
    convert exceptional_map_embedding φ _ _ h using 2 with o
    cases o <;> simp [hNz2, hvs]
  have hQ : ∀ p ∉ Q, valuationOrder2 p (v 0) = 0 ∧ ∀ j : Fin k, valuationOrder2 p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [hNz2]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := quadratic_budget_ineq g k hkLeG2 K' (hDegBound.trans (hK.trans hLogEq))
    (v 0) (fun j => v j.succ) hs' hu' hNotDisc Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with hDefEq2
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [hDefEq2]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * affineHeight2 x := fun x => by
    unfold affineHeight2; rw [← hDefEq2]; field_simp
  have huAux6 : ∀ j : Fin k, affineHeight2 (v j.succ) = affineHeight2 (u j) := fun j => by rw [← hHeight3, hvs]
  have hX : 0 ≤ ∑ j, affineHeight2 (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, affineHeight2 (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * affineHeight2 (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← huAux6]
          have := affine_height_sub_one_le (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, affineHeight2 (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := hEpsilonBound3
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hHeightSumBound : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, affineHeight2 (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← hHeight3, hNz2]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, affineHeight2 (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, affineHeight2 (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk hlog) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine additional_joint_input_proof r K' (k + 1) v T (hDegBound.trans hK) hT hgen fun j => ?_
    rw [← hHeight3, hWitness j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hSqrtBound
    · simpa using hTScale i
  have hPointSet : (∑ q ∈ S, ∑ j, (max 0 (valuationOrder2 q (u j - 1)) : ℝ) * logNorm2 q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (valuationOrder2 p (v j.succ - 1)) : ℝ) * logNorm2 p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := hZeroTerm (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, logNorm2 p ≤ (∑ q ∈ S, logNorm2 q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at hQProp
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine hPointSet.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hkBound6 : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, hHeightSumBound, hdisc, hkBound6, hQ', hG]

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
