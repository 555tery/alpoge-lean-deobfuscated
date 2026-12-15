/- Reading edition
Converts valuations into nonarchimedean absolute values, establishes positivity properties
of their mean, and finds a valuation where the distinguished parameter exceeds one.
-/

import P.Vojta.H.HeightGapIntegralityCertificates

noncomputable section
namespace ArithmeticCore.Vojta.ValuationMeans
open ValuedFunctionFields SearchHeights2 V.SchemeSetting2
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def valuationToAbsoluteValue2 (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem valuation_to_absolute_value_apply (b : Valuation Ω ℝ≥0) (a : Ω) : valuationToAbsoluteValue2 b a = (b a : ℝ) := rfl

theorem valuation_abs_nonarchimedean (b : Valuation Ω ℝ≥0) : IsNonarchimedean (valuationToAbsoluteValue2 b) := fun x y => by
  rw [valuation_to_absolute_value_apply, valuation_to_absolute_value_apply, valuation_to_absolute_value_apply]
  exact_mod_cast b.map_add x y

theorem valuation_pos_of_ne_zero4 (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def bottomStep : FiniteIntermediateField L t := ⟨⊥, inferInstance⟩

theorem valuation_const_le_one (b : NormalizedPlace L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (growthProp : MeanValueAxioms L t)
include growthProp

theorem first_moment_add {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) :
    mean2 (fun b => φ b + ψ b) = mean2 φ + mean2 ψ := growthProp.linear2.add φ ψ hφ hψ

theorem first_moment_const_mul (c : ℝ) {φ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) : mean2 (fun b => c * φ b) = c * mean2 φ :=
  growthProp.linear2.smul c φ hφ

theorem first_moment_mono {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) (h : ∀ b, φ b ≤ ψ b) :
    mean2 φ ≤ mean2 ψ := by
  have hn : IsAdmissiblePlaceFunction fun b => (-1 : ℝ) * φ b := growthProp.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : IsAdmissiblePlaceFunction fun b => ψ b + (-1 : ℝ) * φ b :=
    growthProp.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ mean2 fun b => ψ b + (-1 : ℝ) * φ b :=
    growthProp.linear2.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [first_moment_add growthProp hψ hn, first_moment_const_mul growthProp (-1) hφ] at h1
  linarith

theorem mean_pos_of_nonneg_of_pos {φ : NormalizedPlace L t → ℝ} (hs : IsAdmissiblePlaceFunction φ) (h0 : ∀ b, 0 ≤ φ b) (prodB : NormalizedPlace L t) (hNonneg6 : 0 < φ prodB) :
    0 < mean2 φ := by
  obtain ⟨⟨N, hN⟩, haLe4⟩ := hs
  obtain ⟨hu, -, -⟩ := growthProp.exists_local_uniformizer_pow_factorization N prodB
  have hind : IsAdmissiblePlaceFunction fun b => if NormalizedPlace.MutuallyComparable N prodB b then prodB.positiveOrderInf N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : NormalizedPlace.MutuallyComparable N prodB b ↔ NormalizedPlace.MutuallyComparable N prodB b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := growthProp.off N prodB
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have hKey2 := growthProp.linear2.place N prodB
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ prodB / prodB.positiveOrderInf N := div_pos hNonneg6 hu
  have hle : ∀ b, φ prodB / prodB.positiveOrderInf N * (if NormalizedPlace.MutuallyComparable N prodB b then prodB.positiveOrderInf N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN prodB b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have hOff2 : IsAdmissiblePlaceFunction fun b => φ prodB / prodB.positiveOrderInf N * (if NormalizedPlace.MutuallyComparable N prodB b then prodB.positiveOrderInf N else 0) :=
    growthProp.map₂ (fun u _ => φ prodB / prodB.positiveOrderInf N * u) _ _ (by simp) hind hind
  have hm := first_moment_mono growthProp hOff2 ⟨⟨N, hN⟩, haLe4⟩ hle
  rw [first_moment_const_mul growthProp _ hind, hKey2] at hm
  have : 0 < φ prodB / prodB.positiveOrderInf N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem log_sup_has_finite_degree_steps {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := growthProp.level bottomStep (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have imported_bound_spec : ∀ s : Finset (Fin r),
        AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := growthProp.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := imported_bound_spec Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, hiBound3⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) hiBound3] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem exists_valuation_gt_one (uniformThetaSelfBound : FunctionFieldInputs) (hB : FunctionFieldBase L t) : ∃ b : NormalizedPlace L t, 1 < (b.1 t : ℝ) := by
  have homogeneous_eq_span_variable_pow : Nonempty (NormalizedPlace L t) := by
    obtain ⟨hReduction, π, hπ, -⟩ := growthProp.slot_optional_label_card_le (bottomStep (L := L) (t := t))
    haveI := hReduction
    haveI : Infinite (Place5 L (bottomStep (L := L) (t := t)).1) := uniformThetaSelfBound.liftExt L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place5 L (bottomStep (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := homogeneous_eq_span_variable_pow
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold size2 at h
    linarith
  · have hNonzero : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨hFamily20, hIntegralZero⟩ := growthProp.product _ hNonzero
    have hex : ∃ b' : NormalizedPlace L t, size2 (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := mean_pos_of_nonneg_of_pos growthProp hFamily20 hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold size2 at hb'
      linarith
    have h3 := valuation_const_le_one b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end ValuationMeans

open ValuedFunctionFields ValuationMeans in
theorem valuation_mean_conclusion_of_inputs : certificateHeightGapStatement := by
  intro uniformThetaSelfBound DominatesAckIterates hComparison32 L Ω _ _ _ τ hB r n N x γ hSupp3 hneg
  have growthProp := DominatesAckIterates.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, hfNeZero2, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := hSupp3.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := hSupp3.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have hTauNonneg : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := log_sup_has_finite_degree_steps growthProp (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := log_sup_has_finite_degree_steps growthProp (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨hMulEvalBound, hmf⟩ := growthProp.product f hfNeZero2
  obtain ⟨hsBound8, -⟩ := growthProp.product τ hTauNonneg
  have hBf : IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => (-1 : ℝ) * size2 (b.1 f) :=
    growthProp.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) hMulEvalBound hMulEvalBound
  have hP : IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => max 0 ((-1 : ℝ) * size2 (b.1 τ)) :=
    growthProp.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) hsBound8 hsBound8
  have hFirstMomentZero11 : mean2 (fun b : NormalizedPlace L τ => (-1 : ℝ) * size2 (b.1 f)) = 0 := by
    rw [first_moment_const_mul growthProp (-1) hMulEvalBound, hmf, mul_zero]
  have hmP : 0 < mean2 fun b : NormalizedPlace L τ => max 0 ((-1 : ℝ) * size2 (b.1 τ)) := by
    obtain ⟨prodB, hNonneg6⟩ := exists_valuation_gt_one growthProp uniformThetaSelfBound hB
    refine mean_pos_of_nonneg_of_pos growthProp hP (fun b => le_max_left _ _) prodB ?_
    have : 0 < Real.log (prodB.1 τ : ℝ) := Real.log_pos hNonneg6
    refine lt_max_of_lt_right ?_
    unfold size2
    linarith
  have hfac : ∀ b : NormalizedPlace L τ, valuationToAbsoluteValue2 b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [valuation_to_absolute_value_apply, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have hPoint4 : ∀ b : NormalizedPlace L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * size2 (b.1 f) + max 0 ((-1 : ℝ) * size2 (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have hTPos : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (valuation_pos_of_ne_zero4 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have hSPos : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (valuation_pos_of_ne_zero4 b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have hLe3 : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at hTPos; simp at hTPos
    have hFactorPos4 := valuation_pos_of_ne_zero4 b.1 hfNeZero2
    have hThetaPos3 := valuation_pos_of_ne_zero4 b.1 hTauNonneg
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h hLe3
      have hz : ∀ u, valuationToAbsoluteValue2 b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else truncateCoordinates r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [valuation_to_absolute_value_apply]
        split_ifs with hu
        · exact valuation_const_le_one b (γ (u / 2))
        · unfold truncateCoordinates
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one hTPos]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (hComparison32.le (valuationToAbsoluteValue2 b.1) hc hz).2 (valuation_abs_nonarchimedean b.1)
      rw [hfac, one_mul, valuation_to_absolute_value_apply, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos hTPos n)] at this
    have hK6 := key 0 (by norm_num)
    have k1_2 := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at hK6 k1_2
    have relativeMass := Real.log_le_log (by positivity) hK6
    have l1 := Real.log_le_log (by positivity) k1_2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at relativeMass
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold size2
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    growthProp.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := growthProp.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := growthProp.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : IsAdmissiblePlaceFunction fun b : NormalizedPlace L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    growthProp.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := first_moment_mono growthProp h3 h4 hPoint4
  rw [first_moment_add growthProp h2 hP, first_moment_add growthProp h1 hBf, first_moment_const_mul growthProp _ hA, first_moment_const_mul growthProp _ hC, hFirstMomentZero11] at hm
  show mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end ArithmeticCore.Vojta
