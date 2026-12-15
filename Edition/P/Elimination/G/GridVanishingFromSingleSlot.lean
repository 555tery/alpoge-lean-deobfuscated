/- Reading edition
Combines single-slot coefficient extraction with the one-dimensional grid vanishing
theorem and a decomposition of Witt index weight into slot degrees to handle arbitrary
dimensions.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem embed_witt_coord_injective {d n : ℕ} (l : Fin d) : Function.Injective (embedWittCoord (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjEq : j = j' := congrArg (fun v : CoordIndex (constantDepth d n) => v.1.2) h
  subst hjEq
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem slot_degree_retarget {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : WittMultiIndex (constantDepth 1 n)) :
    slotDegree p (mapDomain (embedWittCoord l) J) l' = if l' = l then slotDegree p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add J J' hIndexJ hJ' =>
    rw [mapDomain_add]
    simp only [slotDegree, map_add] at hIndexJ hJ' ⊢
    rw [hIndexJ, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, slotDegree, slotDegree, Finsupp.weight_single, Finsupp.weight_single]
    have hWitness : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [embedWittCoord, h, hWitness]
    · simp [embedWittCoord, h, Ne.symm h]

private theorem slot_degree_zero_of_off_slot {d n : ℕ} (p : ℕ) (l : Fin d) (b : WittMultiIndex (constantDepth d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : slotDegree p b l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hWitness => by simp [hb v hWitness]

private theorem index_weight_eq_sum_slot_degrees {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : WittMultiIndex (constantDepth d n)) :
    indexWeight p 1 a = ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [indexWeight_eq_sum]
  simp

theorem extendZeroCriterionToAllDimensions : GridVanishingOfCoeffSlices := by
  intro hCoeffExists g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hWeight
  by_contra hQNonneg
  have hSupportWeightLe : ∀ (z : Fin d → ℤ) a, a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support →
      indexWeight p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := slot_degree_of_mem_translate_support ha
    refine le_trans ?_ (mem_weightAtMost_iff.1 hQ q hq)
    rw [index_weight_eq_sum_slot_degrees, index_weight_eq_sum_slot_degrees]
    gcongr with l
    exact_mod_cast hle l
  have hSlotDegreeAdd : ∀ (x y : WittMultiIndex (constantDepth d n)) l, slotDegree p (x + y) l =
      slotDegree p x l + slotDegree p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ gridBound d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support,
        ∀ l ∈ S, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : integerWittPoint p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [integerWittPoint]
      rw [h0, translate_witt_zero, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hQNonneg
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hMem27, hzOff, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := translateWitt _ K (integerWittPoint p K z) Q with hP
      set b : WittMultiIndex (constantDepth d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : WittMultiIndex (constantDepth 1 n) := a.comapDomain (embedWittCoord l) (embed_witt_coord_injective l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hWitness => by
        rw [hb, Finsupp.support_filter] at hWitness
        exact (Finset.mem_filter.1 hWitness).2
      have hab : a = b + mapDomain (embedWittCoord l) I := by
        ext v
        by_cases hWitness : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (embedWittCoord l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hWitness.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : CoordIndex (constantDepth d n) =>
              v.1.1 ≠ l) a (not_not.2 hWitness),
            zero_add, mapDomain_apply_of_injective (embed_witt_coord_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : CoordIndex (constantDepth d n) => v.1.1 ≠ l) a hWitness,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hWitness (congrArg (fun v : CoordIndex (constantDepth d n) => v.1.1) hw).symm
      obtain ⟨c, hc, hcSpec⟩ := hCoeffExists p K d n l b hbl
      have hRetargetDegree : ∀ J : WittMultiIndex (constantDepth 1 n), slotDegree p (mapDomain (embedWittCoord l) J) l =
          slotDegree p J 0 := fun J => by
        rw [slot_degree_retarget]
        simp
      have hOtherDegreeZero : ∀ (J : WittMultiIndex (constantDepth 1 n)) (l' : Fin d), l' ≠ l →
          slotDegree p (mapDomain (embedWittCoord l) J) l' = 0 :=
        fun J l' h => by
          rw [slot_degree_retarget]
          simp [h]
      have hcPNeZero : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weightAtMost p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_weightAtMost_iff.2 fun J hIndexJ => ?_
        have hJ' : b + mapDomain (embedWittCoord l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hIndexJ
        have h1 := hSupportWeightLe z _ hJ'
        rw [index_weight_eq_sum_slot_degrees] at h1
        rw [index_weight_eq_sum_slot_degrees, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (slotDegree p (b + mapDomain (embedWittCoord l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hSlotDegreeAdd, slot_degree_zero_of_off_slot p l b hbl, hRetargetDegree, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : gridBound 1 n (d * M) = gridBound d n M := by
        simp only [gridBound]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound 1 n (d * M)) ∧
          c P ∉ translatedWeightAbove _ K (integerWittPoint p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hcPNeZero (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hOmegaConst : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hOmegaConst, translatedWeightAbove, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_weight_gt_iff, ← hcSpec] at hnot
      push Not at hnot
      obtain ⟨J, hIndexJ, hJSupport⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (embedWittCoord l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hIL : i = l
        · rw [hIL, Pi.add_apply, Pi.single_eq_same, hzOff l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hIL, add_zero]
          exact hMem27 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hzOff i hi.2]
      · have e : integerWittPoint p K (z + Pi.single l (ω 0)) = integerWittPoint p K (Pi.single l (ω 0)) + integerWittPoint p K z := by
          funext i
          simp [integerWittPoint, add_comm]
        rw [e, translate_witt_add, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hIndexJ
      · rw [hSlotDegreeAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, slot_degree_zero_of_off_slot p l b hbl, zero_add, hRetargetDegree]
          rw [index_weight_eq_sum_slot_degrees, Fin.sum_univ_one] at hJSupport
          exact hJSupport
        · have hSlotNe : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => slotDegree p x l') hab
          simp only [hSlotDegreeAdd, hOtherDegreeZero _ l' hSlotNe, add_zero] at e
          rw [hOtherDegreeZero _ l' hSlotNe, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hMem27, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < indexWeight p 1 a := mem_weight_gt_iff.1 (hWeight z hMem27) a ha
  rw [index_weight_eq_sum_slot_degrees] at h2
  have h3 : ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end ArithmeticCore.PolynomialElimination
