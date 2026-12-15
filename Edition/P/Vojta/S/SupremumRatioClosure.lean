/- Reading edition
Shows that ratios of absolute value suprema are closed under suprema and infima over
families with few optimal indices and under predicate case splits, assembling the ratio
closure rules.
-/

import P.Vojta.S.SupRatioDefinabilityClosure
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace SupRatioClosure
variable {P : Type} [HasSize P] {V : P → Type}

theorem iSup_of_fewOptimal (ha : AlgebraicClosureRules) {I : P → Type} {F : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (hF : IsRatioOfValuationSuprema (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : IsRatioOfValuationSuprema V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := exists_supRatio_repr hF
  have hc : IsSupOfAbsoluteValues (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine IsSupOfAbsoluteValues.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (IsSupOfAbsoluteValues.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (shiftChain_of_size_le fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (IsSupOfAbsoluteValues.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (shiftChain_of_size_le fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := IsSupOfAbsoluteValues.abelianProd ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (ShiftChainCondition.sigma2 .id')) hc
    fun _ => Finset.univ
  have hN' := IsSupOfAbsoluteValues.iSup_of_few_optimal ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := IsSupOfAbsoluteValues.abelianProd ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine supRatio_of_div hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have chartData4 : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), chartData4, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem iInf_of_fewOptimal (ha : AlgebraicClosureRules) {I : P → Type} {F : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (hF : IsRatioOfValuationSuprema (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : IsRatioOfValuationSuprema V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := supRatio_prod ha hI hF fun _ => Finset.univ
  have hG : IsRatioOfValuationSuprema (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    supRatio_prod ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (ShiftChainCondition.sigma2 .id'))
      (supRatio_pull ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (shiftChain_of_size_le fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := iSup_of_fewOptimal ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact supRatio_congr (supRatio_mul ha hP (supRatio_inv ha hS)) fun π τ =>
    ciInf_eq_prod_mul_inv_ciSup (F π τ) fun i => supRatio_nonneg hF ⟨π, i⟩ τ

theorem cases_of_predicate (ha : AlgebraicClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} (p : P → Prop)
    (h₁ : IsRatioOfValuationSuprema (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : IsRatioOfValuationSuprema (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : IsRatioOfValuationSuprema V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := exists_supRatio_repr h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := exists_supRatio_repr h₂
  refine supRatio_of_div (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (IsSupOfAbsoluteValues.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (IsSupOfAbsoluteValues.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end SupRatioClosure

open SupRatioClosure in
theorem ratio_rules_statement_holds : ratioRulesStatement := by
  intro ha
  refine
    { pull := fun h t => supRatio_pull ha h t
      atom := fun hf => supRatio_of_div (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha hf) (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := supRatio_of_div (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha ha.zero) (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := supRatio_of_div (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha ha.one) (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => supRatio_mul ha hf hg
      inv := fun hf => supRatio_inv ha hf
      pow := ?_
      max := fun hf hg => supRatio_max ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine supRatio_congr (supRatio_prod ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (IsAdmissible8.fin hn)
      (supRatio_pull ha hf (ShiftChainCondition.sigma2 .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI hIndexJ
    refine cases_of_predicate ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine supRatio_congr (hI _ Subtype.val (ShiftChainCondition.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine supRatio_congr (hIndexJ _ Subtype.val (ShiftChainCondition.val .id') fun π => Classical.choose (exists_inr_of_not_exists_inl _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (exists_inr_of_not_exists_inl _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (ShiftChainCondition.sigma2 .id') Sigma.snd
    exact ⟨iSup_of_fewOptimal ha hI hF, iInf_of_fewOptimal ha hI hF, fun s => supRatio_prod ha hI hF s⟩

end ArithmeticCore.Vojta
