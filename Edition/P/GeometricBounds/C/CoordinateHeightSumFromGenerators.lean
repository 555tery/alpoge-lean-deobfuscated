/- Reading edition
Proves growth bounds b+b+2 ≤ G b and b² ≤ G b, place norms of one, monotone factorial log
bounds, and combines them to obtain coordinate sums from generator sums.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Height Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

private theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_mono55 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

private theorem forGenericSequence_antitone2 {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] {z :
    ScaledPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ContainsElementsOfSize z e') : X.ContainsElementsOfSize z e :=
  fun f hf => hz f (algOfSize_mono55 h hf)

private theorem double_add_two_and_sq_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem val_one6 {K F : Type} [Field K] [Field F] (z : ScaledPoint K F) : z.val 1 = 1 := by
  unfold ScaledPoint.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem place_norm_one3 {E : Type} [Field E] [NumberField E] (w : IndexSet E) : w.norm 1 = 1 := by
  cases w <;> simp [IndexSet.norm]

private theorem log_bound_factorial_mono (hP : ProductFormulaProperties) {E : Type} [Field E] [NumberField E] (w : IndexSet E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (factorialPNat a)) ≤ log (w.bound (factorialPNat b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : factorialPNat b = factorialPNat a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, factorialPNat]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (factorialPNat a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem coordinate_sum_from_generator_sum : CoordinateSumFromGeneratorSum := by
  intro hP hGridEval G G' hL hV hBControl hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, point_count_hypotheses_is_formula⟩ := (hGridEval n X).2 s hS
  set standardPencil := finrank ℚ E with hFinrankPos
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := double_add_two_and_sq_le_growth hG
  have b1 : 2 * s + 2 ≤ G s := by have := hb s; omega
  have b2 : G (2 * s + 2) ≤ G (G s) := hG.1 b1
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have first_index_card_le_two_pow_T : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) b2).trans (hb (G (G s))).2
  have first_construction_cost_le_size : s₀ + standardPencil ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have first_size_le_two_pow_T : G (s₀ + standardPencil) ≤ G (G (G (G (G s)))) := hG.1 first_construction_cost_le_size
  have hFirstBound : G (G (s₀ + standardPencil)) ≤ G^[6] s := hG.1 first_size_le_two_pow_T
  have hSumLeIterate : standardPencil + G (s₀ + standardPencil) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have h6 : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have hImageBound5 : G (s₀ + standardPencil) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have hRLower4 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have hGPos : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have hLt : X.ContainsElementsOfSize z (G (s₀ + standardPencil)) := forGenericSequence_antitone2 (hImageBound5.trans h6) hz
  have hz2 : X.ContainsElementsOfSize z (G (G (s₀ + standardPencil))) := forGenericSequence_antitone2 (hFirstBound.trans h6) hz
  have hz3 : X.ContainsElementsOfSize z (G (2 * s + 2)) := forGenericSequence_antitone2 (hRLower4.trans h6) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have hNonzero5 : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have hGenProp : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.StructuralData s₀ x := ⟨by have := point_count_hypotheses_is_formula.1; omega, fun b =>
      algOfSize_mono55 hss (point_count_hypotheses_is_formula.2 b.succ)⟩
  have hn : n ≤ G (s₀ + standardPencil) := by have := hS.2.1; have := hb (s₀ + standardPencil); omega
  have hMainBound := (hF s₀ n d X x hx0 hNonzero5 hGenProp hτ hxF E z hLt).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => algOfSize_mono55 (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [log_bound_factorial_mono hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, hSupport24, hSumNonneg24, hc⟩ := hBControl (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, val_one6] at this
  have hPointwise : ∀ w : IndexSet E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, val_one6, place_norm_one3]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (point_count_hypotheses_is_formula.2 i.succ)
  have hDepK : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (hSupport24.subset fun w hw => ?_) hSupport24 fun w => (hPointwise w).2
    simp only [Function.mem_support] at hw ⊢
    intro hWeightLeFour
    exact hw (le_antisymm (hWeightLeFour ▸ (hPointwise w).2) (hPointwise w).1)
  have hOrderNonneg5 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have hGBound3 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt hGPos)
  have hdr : (standardPencil : ℝ) ≤ s := by exact_mod_cast hd
  have hDEstimate : 0 ≤ (standardPencil : ℝ) + X.parameterLogHeight z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (standardPencil + X.parameterLogHeight z) < 0 := mul_neg_of_pos_of_neg hGBound3 hneg
    linarith
  have hS0Eq2 : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have hAux : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.parameterLogHeight z / (s + 1) + standardPencil := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (standardPencil + X.parameterLogHeight z)) := by
          apply mul_le_mul_of_nonneg_left (hDepK.trans hSumNonneg24) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (standardPencil + X.parameterLogHeight z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hS0Eq2]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (standardPencil + X.parameterLogHeight z) / (s + 1) := by field_simp
      _ ≤ X.parameterLogHeight z / (s + 1) + standardPencil := by
          rw [add_div, add_comm]
          have : (standardPencil : ℝ) / (s + 1) ≤ standardPencil :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (standardPencil : ℝ) + G (s₀ + standardPencil) ≤ G' s := by exact_mod_cast hSumLeIterate.trans h6
  linarith
