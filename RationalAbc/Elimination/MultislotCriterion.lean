import RationalAbc.Elimination.OneSlotCriterion
import RationalAbc.Elimination.SlotSlice

/-!
# Extend the one-slot grid criterion to all slots

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M58460.
Induct on the finite set of slots already translated. A nonzero
coefficient with small weight in each processed slot is maintained.
The slice in the next slot is nonzero, so its one-slot zero criterion
produces a new small-weight coefficient without altering earlier slots.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 91
def MultislotCriterionReduction : Prop :=
  SliceCommutesWithTranslation → GridZeroCriterion 1 → ∀ d, GridZeroCriterion d

section Translation
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K]

-- Project 11 · P.M44118 · lines 249–252 · adapted
theorem translate_zero : translateWitt dep K (0 : WittFamily p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  have hz : mapFamily (C : K →+* WittCoordinatePolynomial K dep) (0 : WittFamily p ι K) = 0 := by
    funext l
    exact map_zero (WittVector.map _)
  rw [translateWitt, hz, zero_add, evalWitt_variables]
  rfl

-- Project 11 · P.M44118 · lines 254–257 · adapted
theorem translate_add (y y' : WittFamily p ι K) (Q : WittCoordinatePolynomial K dep) :
    translateWitt dep K (y + y') Q = translateWitt dep K y (translateWitt dep K y' Q) := by
  change evalWitt K dep (mapFamily (C : K →+* WittCoordinatePolynomial K dep) (y + y') +
    wittVariables p dep K) Q =
    translateWitt dep K y (evalWitt K dep
      (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y' + wittVariables p dep K) Q)
  rw [map_evalWitt, mapFamily_add, mapFamily_comp]
  have hc : (translateWitt dep K y : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep).comp
      (C : K →+* WittCoordinatePolynomial K dep) = C :=
    (translateWitt dep K y).comp_algebraMap
  rw [hc, mapFamily_add]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  simp only [Pi.add_apply, map_add]
  change _ = _ + WittVector.truncate (dep l)
    (mapFamily (evalWitt K dep (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y +
      wittVariables p dep K) : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep)
        (wittVariables p dep K) l)
  rw [truncate_eval_variables]
  simp only [Pi.add_apply, map_add]
  abel

-- Project 11 · P.M44118 · lines 277–292 · adapted
theorem support_translate [DecidableEq ι] {y : WittFamily p ι K} {a : WittMultiIndex dep}
    {Q : WittCoordinatePolynomial K dep} (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, slotDegree p a l ≤ slotDegree p b l) ∧
      ∀ l, y l = 0 → slotDegree p a l = slotDegree p b l := by
  rw [MvPolynomial.mem_support_iff] at ha
  change (evalWitt K dep (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y +
    wittVariables p dep K) Q).coeff a ≠ 0 at ha
  rw [evalWitt_derivative, (wittDerivative p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hnonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := support_derivative hc
  refine ⟨b, hb, fun l => by rw [e, Pi.add_apply]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : slotDegree p c l = 0 := by
    rw [slotDegree, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : v.1.1 ≠ l := by
      rintro rfl
      refine hnonzero ?_
      rw [evalWitt, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hv)]
    simp [hne]
  rw [e, Pi.add_apply, h0, zero_add]

end Translation

-- Project 11 · P.M58460 · lines 9–15 · adapted
private theorem embed_injective {d n : ℕ} (l : Fin d) : Function.Injective (slotEmbed (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have hjEq : j = j' := congrArg (fun v : WittCoordIdx (constantDepth d n) => v.1.2) h
  subst hjEq
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

-- Project 11 · P.M58460 · lines 17–31 · adapted
private theorem slotDegree_embed {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : WittMultiIndex (constantDepth 1 n)) :
    slotDegree p (mapDomain (slotEmbed l) J) l' = if l' = l then slotDegree p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add J J' hJ hJ' =>
    rw [mapDomain_add]
    simp only [slotDegree, map_add] at hJ hJ' ⊢
    rw [hJ, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, slotDegree, slotDegree, Finsupp.weight_single, Finsupp.weight_single]
    have hv : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [slotEmbed, h, hv]
    · simp [slotEmbed, h, Ne.symm h]

-- Project 11 · P.M58460 · lines 33–36 · adapted
private theorem slotDegree_off {d n : ℕ} (p : ℕ) (l : Fin d) (b : WittMultiIndex (constantDepth d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : slotDegree p b l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hv => by simp [hb v hv]

-- Project 11 · P.M58460 · lines 38–41 · adapted
private theorem unit_weight_sum {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : WittMultiIndex (constantDepth d n)) :
    indexWeight p 1 a = ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [indexWeight_eq_sum]
  simp

-- Project 11 · P.M58460 · lines 43–161 · adapted
theorem multislot_zero_criterion_of_one_slot : MultislotCriterionReduction := by
  intro hSlice g₁ d n M p _ hB K _ _ _ θ Q hθ hQ hGrid
  by_contra hNonzero
  have hTranslateBound : ∀ (z : Fin d → ℤ) a, a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support → indexWeight p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := support_translate ha
    refine le_trans ?_ (mem_weightAtMost_iff.1 hQ q hq)
    rw [unit_weight_sum, unit_weight_sum]
    gcongr with l
    exact_mod_cast hle l
  have hDegreeAdd : ∀ (x y : WittMultiIndex (constantDepth d n)) l, slotDegree p (x + y) l = slotDegree p x l + slotDegree p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ gridBound d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (translateWitt _ K (integerWittPoint p K z) Q).support,
        ∀ l ∈ S, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : integerWittPoint p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [integerWittPoint]
      rw [h0, translate_zero, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 hNonzero
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, hz, hzOff, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := translateWitt _ K (integerWittPoint p K z) Q with hP
      set b : WittMultiIndex (constantDepth d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : WittMultiIndex (constantDepth 1 n) := a.comapDomain (slotEmbed l) (embed_injective l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v hv => by
        rw [hb, Finsupp.support_filter] at hv
        exact (Finset.mem_filter.1 hv).2
      have hab : a = b + mapDomain (slotEmbed l) I := by
        ext v
        by_cases hv : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (slotEmbed l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext hv.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : WittCoordIdx (constantDepth d n) => v.1.1 ≠ l) a (not_not.2 hv),
            zero_add, mapDomain_apply_of_injective (embed_injective l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : WittCoordIdx (constantDepth d n) => v.1.1 ≠ l) a hv,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact hv (congrArg (fun v : WittCoordIdx (constantDepth d n) => v.1.1) hw).symm
      obtain ⟨c, hc, hComm⟩ := hSlice p K d n l b hbl
      have hSlot : ∀ J : WittMultiIndex (constantDepth 1 n), slotDegree p (mapDomain (slotEmbed l) J) l = slotDegree p J 0 := fun J => by
        rw [slotDegree_embed]
        simp
      have hOther : ∀ (J : WittMultiIndex (constantDepth 1 n)) (l' : Fin d), l' ≠ l → slotDegree p (mapDomain (slotEmbed l) J) l' = 0 :=
        fun J l' h => by
          rw [slotDegree_embed]
          simp [h]
      have hSliceNonzero : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ weightAtMost p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_weightAtMost_iff.2 fun J hJ => ?_
        have hJ' : b + mapDomain (slotEmbed l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 hJ
        have h1 := hTranslateBound z _ hJ'
        rw [unit_weight_sum] at h1
        rw [unit_weight_sum, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (slotDegree p (b + mapDomain (slotEmbed l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [hDegreeAdd, slotDegree_off p l b hbl, hSlot, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : gridBound 1 n (d * M) = gridBound d n M := by
        simp only [gridBound]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound 1 n (d * M)) ∧
          c P ∉ vanishingAt _ K (integerWittPoint p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact hSliceNonzero (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have hOmega : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hOmega, vanishingAt, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_weightAbove_iff, ← hComm] at hnot
      push Not at hnot
      obtain ⟨J, hJ, hSmall⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (slotEmbed l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases hiEq : i = l
        · rw [hiEq, Pi.add_apply, Pi.single_eq_same, hzOff l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne hiEq, add_zero]
          exact hz i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, hzOff i hi.2]
      · have e : integerWittPoint p K (z + Pi.single l (ω 0)) = integerWittPoint p K (Pi.single l (ω 0)) + integerWittPoint p K z := by
          funext i
          simp [integerWittPoint, add_comm]
        rw [e, translate_add, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 hJ
      · rw [hDegreeAdd]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, slotDegree_off p l b hbl, zero_add, hSlot]
          rw [unit_weight_sum, Fin.sum_univ_one] at hSmall
          exact hSmall
        · have hlNe : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => slotDegree p x l') hab
          simp only [hDegreeAdd, hOther _ l' hlNe, add_zero] at e
          rw [hOther _ l' hlNe, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, hz, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < indexWeight p 1 a := mem_weightAbove_iff.1 (hGrid z hz) a ha
  rw [unit_weight_sum] at h2
  have h3 : ∑ l, (slotDegree p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

-- Only the earlier level-zero reduction remains as an explicit hypothesis.
theorem multislot_zero_criterion (reduce : LevelZeroReduction) (d : ℕ) : GridZeroCriterion d :=
  multislot_zero_criterion_of_one_slot slice_commutes_with_translation (one_slot_zero_criterion reduce) d

end RationalAbcReading.Elimination
