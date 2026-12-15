/- Reading edition
Proves the relative height of a regular model equals minus the finite sum of local
contributions plus half-log archimedean terms, by converting positive and negative
extended-real tsums into a finite sum.
-/

module

public import P.AbelianHeights.H.HeightAndThetaIdealStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

private lemma ereal_coe_finset_sum3 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma tsum_toENNReal_eq_sum_pos_part {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ i ∈ S, max (t i) 0 : ℝ) : EReal) := by
  have h₁ : ∀ i, ((t i : EReal)).toENNReal = ENNReal.ofReal (max (t i) 0) := fun i => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rcases le_total (t i) 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos]
    · simp [h]
  simp only [h₁]
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [hS i hi]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _)]

private lemma tsum_pos_sub_neg_eq_finsum {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with hS4
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [hS4, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [tsum_toENNReal_eq_sum_pos_part t S hS, tsum_toENNReal_eq_sum_pos_part (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem rel_height_formula_holds : relHeightFormula := by
  intro g L K _ _ _ _ m hreg hfin hMCond
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.finLogNorm2 w).toReal with htDef2
  have hF : ∀ w, m.finLogNorm2 w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (hMCond w).1 (hMCond w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, htDef2] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have hDegEq : m.finLogNormSum2 = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold ImportedTopFormModel.finLogNormSum2
    simp only [hF]
    exact tsum_pos_sub_neg_eq_finsum t ht
  have hSup4 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) =
      (((1 / 2 : ℝ) * Real.log (m.archSqNorm2 s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold ImportedTopFormModel.relFaltingsHeight2
  rw [hDegEq, Finset.sum_congr rfl fun s _ => hSup4 s, ← ereal_coe_finset_sum3, ← EReal.coe_add,
    ← EReal.coe_neg]

end ArithmeticCore.AbelianHeights2
