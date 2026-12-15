/- Reading edition
Combines a finite estimate for truncated sums with place restriction formulas and a family
inequality specialized to one divisor.
-/

module
public import P.Arithmetic.F.FinitePlaceSumsAndExceptionalSets

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.MainInequalityConsequencesReduction
open NumberField Module TopologicalSpace Variety2

private theorem exists_finset_finsum_sub_min_le {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

theorem truncated_bound_of_family_inequality (hW : WeilFunctionFiniteSupport) (hU : GenericProperClosedFacts) (hS : SumLogNormAbovePlacesBound)
    (h : boundedDegreeLocalHeightBound) : boundedDegreeTruncatedCountBound := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, hZZero, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, hZClosed, hZSuperset, hZSupp⟩ := exists_proper_closed_superset_support hU D Z₀ hZZero
  refine ⟨Z, hZClosed, fun S lK lD lA hLMem hLD hlAux => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H lK lA (fun _ => lD) hLMem hlAux (fun _ => hLD)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D lD hLD F P fun hx => hP (hZSupp hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    exists_finset_finsum_sub_min_le (n := fun w : IndexSet F => w.logNorm2) hfin logNorm_nonneg2
      (fun w => ∃ v ∈ S, w.IsCompatibleOver v) (fun w => ∀ v ∈ S, ¬ w.IsCompatibleOver v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (hZSuperset hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => lD F P w - w.logNorm2)] at hT
  have hCAtT := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have hSumDivLeMax : (∑ w ∈ T₁, w.logNorm2) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (hCAtT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change lK.height2 P + (∑ᶠ w, lD F P w) / finrank k F ≤
    (∑ᶠ (w : IndexSet F) (_ : ∀ v ∈ S, ¬ w.IsCompatibleOver v), min (lD F P w) w.logNorm2) / finrank k F +
      relLogDiscriminant k F + ε * lA.height2 P + (C₀ + max C 0)
  linarith

end ArithmeticCore.Complete2.MainInequalityConsequencesReduction
