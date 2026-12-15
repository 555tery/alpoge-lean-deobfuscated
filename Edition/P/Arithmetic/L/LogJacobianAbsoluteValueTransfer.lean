/- Reading edition
Combines valuation transfer, determinant size estimates and factorial bounds to control
specialized logarithmic Jacobian ratios, including a strict nonarchimedean inequality.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open NumberField ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open Fintype (card)

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hRealization⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hRealization⟩

private theorem contains_bounded_elements_antitone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : RationalPoint2 K F} {e e' : ℕ}
    (h : e ≤ e') (hz : ContainsAlgebraicElementsOfSize e' y z) : ContainsAlgebraicElementsOfSize e y z := fun f hf => hz f (alg_of_size_mono2 h hf)

private theorem val_eq_phi_of_mem16 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [RationalPoint2.val, hx]

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem16 z (zero_mem _)]; exact map_zero z.φ

private theorem ne_zero_of_val_ne_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K}
    (h : z.val x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (val_zero2 z)

private theorem val_inv15 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, val_zero2, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [val_eq_phi_of_mem16 z hx, val_eq_phi_of_mem16 z hx', ← map_mul]
    have h1 : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : z.A) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [h1, map_one]

private theorem abs_nat_eq_one_of_factorial_eq_one {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {M N : ℕ} (hM : w (M.factorial : F) = 1) (hN : 0 < N) (hNM : N ≤ M) : w (N : F) = 1 := by
  have hle : ∀ n : ℕ, w (n : F) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
  have hmul : w (N : F) * w (k : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, ← hk, hM]
  refine le_antisymm (hle N) ?_
  nlinarith [hle k, w.nonneg (k : F), w.nonneg (N : F)]

private theorem component_entropy_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) : 0 ≤ archimedeanFactor2 w n := by
  unfold archimedeanFactor2; split_ifs <;> positivity

private theorem component_entropy_mono {F : Type} [Field F] (w : AbsoluteValue F ℝ) {m n : ℕ} (h : m ≤ n) :
    archimedeanFactor2 w m ≤ archimedeanFactor2 w n := by
  unfold archimedeanFactor2; split_ifs
  · exact le_rfl
  · exact_mod_cast h

private theorem log_jacobian_ratio_and_inv_size {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) (hIndexJ : LogJacobianSizeBound G^[4]) {E : IndependentParameterField}
    {g s : ℕ} {D : Fin s → Derivation ℚ E.K E.K} {τ : Fin s → E.K} (b : Fin s) {f : E.K} (hE4 : card E.τ ≤ g)
    (hs : s ≤ g) (hD : ∀ a i, AlgOfSize2 g E.y (D a (E.y i))) (hτ : ∀ a, AlgOfSize2 (G g) E.y (τ a))
    (hf : AlgOfSize2 (G g) E.y f) :
    AlgOfSize2 (G^[6] g) E.y (logJacobianRatio D τ b f) ∧ AlgOfSize2 (G^[7] g) E.y (logJacobianRatio D τ b f)⁻¹ := by
  have hg : g ≤ G g := (hG.lowerTail g).le
  have hJac : ∀ u : Fin s → E.K, (∀ a, AlgOfSize2 (G g) E.y (u a)) →
      AlgOfSize2 (G^[5] g) E.y (logJacobianDet D u) ∧ AlgOfSize2 (G^[5] g) E.y (logJacobianDet D u)⁻¹ := fun u hu =>
    hIndexJ E (G g) s D u (hE4.trans hg) (hs.trans hg) (fun a i => alg_of_size_mono2 hg (hD a i)) hu
  have hInd2 : ∀ a, AlgOfSize2 (G g) E.y (Function.update τ b f a) := by
    intro a
    rcases eq_or_ne a b with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact hτ a
  have hSix2 : G^[6] g = G (G^[5] g) := Function.iterate_succ_apply' G 5 g
  have hSeven : G^[7] g = G (G^[6] g) := Function.iterate_succ_apply' G 6 g
  have hρ : AlgOfSize2 (G^[6] g) E.y (logJacobianRatio D τ b f) := by
    rw [logJacobianRatio, div_eq_mul_inv, hSix2]
    exact (hL.1 E (G^[5] g) _ _ (hJac _ hInd2).1 (hJac τ hτ).2).2.1
  exact ⟨hρ, by rw [hSeven]; exact (hL.1 E _ _ _ hρ hρ).2.2.2.1⟩

theorem ratio_transfer_of_valuation_bounds : RatioTransferOfValuationBounds := by
  intro G hG hL hC hWeightEq3 hEval2 hIndexJ E g s γ _ c D τ b hc hs hD hτ hTransform10 F _ _ z w hz hzJ hLocal3 x hAlgebraic15 hx
  have hg : g ≤ G g := (hG.lowerTail g).le
  have hA : ∀ {i : ℕ} {f : E.K}, i ≤ 12 → AlgOfSize2 (G^[i] g) E.y f → f ∈ z.A := fun hi hf =>
    hz _ (alg_of_size_mono2 (hG.iterate_growth_le_tower hi le_rfl) hf)
  have hsize := fun f (hf : AlgOfSize2 (G g) E.y f) =>
    log_jacobian_ratio_and_inv_size hG hL hIndexJ b hc.1 hs hD (fun a => (hτ a).2) hf
  obtain ⟨hρ, hRhoIntegrable⟩ := hsize x (alg_of_size_mono2 hg hx)
  have hLiftMap2 : logJacobianRatio D τ b x ∈ z.A := hA (by norm_num) hρ
  have hInvMemA6 : (logJacobianRatio D τ b x)⁻¹ ∈ z.A := hA (by norm_num) hRhoIntegrable
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize2 (G g) E.y f}
  have hS : ∀ f : S, f.1 ∈ gen c ∧ AlgOfSize2 (G g) E.y f.1 := fun f => f.2
  have hCover21 := hC E (G g) (hc.1.trans hg)
  have hSFinite : S.Finite := hCover21.1.subset fun f hf => hf.2
  let _ : Fintype S := hSFinite.fintype
  have hCardS : card S ≤ G^[2] g := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun f hf => hf.2) hCover21.1).trans hCover21.2
  have h7 : ∀ {i : ℕ}, i ≤ 7 → G^[i] g ≤ G^[7] g := fun hi => hG.iterate_growth_le_tower hi le_rfl
  have hE4 : card E.τ ≤ G^[7] g := hc.1.trans (hG.le_growth_iterate 7 g)
  have hDivBound : ∀ f : S, AlgOfSize2 (G^[7] g) E.y (logJacobianRatio D τ b f) := fun f =>
    alg_of_size_mono2 (h7 (by norm_num)) (hsize f.1 (hS f).2).1
  have hProduct4 : G^[8] g = G (G^[7] g) := Function.iterate_succ_apply' G 7 g
  have hgen : ContainsAlgebraicElementsOfSize (G (G^[7] g)) E.y z := by
    rw [← hProduct4]; exact contains_bounded_elements_antitone (hG.iterate_growth_le_tower (by norm_num) le_rfl) hz
  have hNLeMul : ∀ {N : ℕ}, N ≤ G (G^[7] g) → N ≤ G^[12] g := fun h =>
    h.trans (by rw [← hProduct4]; exact hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hVal2 : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      ∀ strict : Prop, (∀ f : S, RatioValuationBound O strict (algebraMap E.K _ (logJacobianRatio D τ b f)) (algebraMap E.K _ f)) →
        RatioValuationBound O strict (algebraMap E.K _ (logJacobianRatio D τ b x)) (algebraMap E.K _ x) :=
    fun O hO strict h => hEval2 E g s γ c D τ b hc hTransform10 O hO strict
      (fun f hf hFrameEstimate => h ⟨f, (⟨hf, hFrameEstimate⟩ : f ∈ gen c ∧ AlgOfSize2 (G g) E.y f)⟩) x hAlgebraic15 hx
  have saturated_subring_count_le : ∃ N : ℕ, 0 < N ∧ N ≤ G^[12] g ∧
      w (N : F) * w (z.val (logJacobianRatio D τ b x)) ≤ archimedeanFactor2 w (G^[12] g) := by
    by_cases h0 : z.val (logJacobianRatio D τ b x) = 0
    · refine ⟨1, one_pos, by have := hG.add_le_iterate 12 g; omega, ?_⟩
      rw [h0, map_zero, mul_zero]; exact component_entropy_nonneg w _
    have hNonzero : logJacobianRatio D τ b x ≠ 0 := ne_zero_of_val_ne_zero2 z h0
    have hr0 : algebraMap E.K (AlgebraicClosure E.K) (logJacobianRatio D τ b x) ≠ 0 := (map_ne_zero _).2 hNonzero
    obtain ⟨N, hN, hNBound, k, hk⟩ := hWeightEq3 E (G^[7] g) S Unit (fun f => logJacobianRatio D τ b f)
      (fun _ => (logJacobianRatio D τ b x)⁻¹)
      ⟨hE4, hCardS.trans (h7 (by norm_num)), hDivBound⟩
      ⟨hE4, by rw [Fintype.card_unit]; have := hG.add_le_iterate 7 g; omega, fun _ => hRhoIntegrable⟩
      (fun O hO ha => ⟨(), by
        have hr := (hVal2 O hO False fun f => ⟨(O.valuation_le_one_iff _).2 (ha f), fun h => h.elim⟩).1
        rw [map_inv₀]
        exact (O.valuation.one_le_val_iff (inv_ne_zero hr0)).2 (by rwa [inv_inv])⟩)
      F z w hgen (fun f => (hLocal3 f.1 (hS f).1 (hS f).2).1)
    rw [val_inv15 z hLiftMap2 hInvMemA6, map_inv₀] at hk
    have hpos : 0 < w (z.val (logJacobianRatio D τ b x)) := w.pos h0
    refine ⟨N, hNBound, hNLeMul hN, ?_⟩
    calc w (N : F) * w (z.val (logJacobianRatio D τ b x))
        ≤ archimedeanFactor2 w (G (G^[7] g)) * (w (z.val (logJacobianRatio D τ b x)))⁻¹ * w (z.val (logJacobianRatio D τ b x)) :=
          mul_le_mul_of_nonneg_right hk hpos.le
      _ = archimedeanFactor2 w (G (G^[7] g)) := inv_mul_cancel_right₀ hpos.ne' _
      _ ≤ archimedeanFactor2 w (G^[12] g) := component_entropy_mono w (hNLeMul le_rfl)
  refine ⟨saturated_subring_count_le, fun hna hfac hx1 hτ1 => ?_⟩
  have hs1 : ∀ n : ℝ, archimedeanFactor2 w n = 1 := fun n => by simp [archimedeanFactor2, hna]
  obtain ⟨N, hNBound, hNM, hwAux⟩ := saturated_subring_count_le
  rw [hs1, abs_nat_eq_one_of_factorial_eq_one w hna hfac hNBound hNM, one_mul] at hwAux
  refine lt_of_le_of_ne hwAux fun hRhoIneq => ?_
  have hNonzero : logJacobianRatio D τ b x ≠ 0 :=
    ne_zero_of_val_ne_zero2 z fun h => by rw [h, map_zero] at hRhoIneq; exact zero_ne_one hRhoIneq
  have hNonzero5 : x ≠ 0 := ne_zero_of_val_ne_zero2 z fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have hxA : x ∈ z.A := hA (i := 0) (by norm_num) hx
  have hxi : AlgOfSize2 (G g) E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hXInvMem : x⁻¹ ∈ z.A := hA (i := 1) (by norm_num) hxi
  have hfi : ∀ f : S, AlgOfSize2 (G^[2] g) E.y (f : E.K)⁻¹ := fun f =>
    (hL.1 E (G g) f f (hS f).2 (hS f).2).2.2.2.1
  let a : S ⊕ Unit ⊕ Unit ⊕ Unit → E.K := Sum.elim (fun f => logJacobianRatio D τ b f)
    (Sum.elim (fun _ => x) (Sum.elim (fun _ => x⁻¹) fun _ => (logJacobianRatio D τ b x)⁻¹))
  let small : S → E.K := fun f =>
    if w (z.val f) = 1 then logJacobianRatio D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹
  have hFa : E.StructuralData (G^[7] g) a := by
    refine ⟨hE4, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit]
      have h3 := hG.add_le_iterate 3 g
      have := hG.val_add_le (i := 3) (x := card S) (y := 3) (hCardS.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
        (by omega)
      have h4 : G^[3 + 1] g ≤ G^[7] g := h7 (by norm_num)
      omega
    · rintro (f | _ | _ | _)
      · exact hDivBound f
      · exact alg_of_size_mono2 (hG.le_growth_iterate 7 g) hx
      · exact alg_of_size_mono2 (h7 (i := 1) (by norm_num)) hxi
      · exact hRhoIntegrable
  have hF2 : E.StructuralData (G^[7] g) small := by
    refine ⟨hE4, hCardS.trans (h7 (by norm_num)), fun f => ?_⟩
    show AlgOfSize2 (G^[7] g) E.y
      (if w (z.val f) = 1 then logJacobianRatio D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)
    split_ifs
    · exact hDivBound f
    · exact alg_of_size_mono2 (h7 (i := 1) (by norm_num)) (hS f).2
    · exact alg_of_size_mono2 (h7 (by norm_num)) (hfi f)
  have hValuationSubring : ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
      (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (small k)) := by
    intro O hO ha
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hmem : ∀ i, O.valuation (algebraMap E.K _ (a i)) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (ha i)
    have hxv : O.valuation (algebraMap E.K _ x) = 1 := by
      refine le_antisymm (hmem (.inr (.inl ()))) ((O.valuation.one_le_val_iff ((map_ne_zero _).2 hNonzero5)).2 ?_)
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inl ())))
    have hValInv : 1 ≤ O.valuation (algebraMap E.K _ (logJacobianRatio D τ b x)) := by
      refine (O.valuation.one_le_val_iff ((map_ne_zero _).2 hNonzero)).2 ?_
      rw [← map_inv₀]; exact hmem (.inr (.inr (.inr ())))
    have hunit : ∀ f : S, RatioValuationBound O True (algebraMap E.K _ (logJacobianRatio D τ b f)) (algebraMap E.K _ f) := by
      intro f
      refine ⟨hmem (.inl f), fun _ hf1 => ?_⟩
      have hk : O.valuation (algebraMap E.K _
          (if w (z.val f) = 1 then logJacobianRatio D τ b f else if w (z.val f) < 1 then f else (f : E.K)⁻¹)) < 1 :=
        imported_bound_spec f
      split_ifs at hk
      · exact hk
      · exact absurd hf1 hk.ne
      · rw [map_inv₀, map_inv₀, hf1, inv_one] at hk; exact absurd hk (lt_irrefl 1)
    exact absurd hValInv (not_le.2 ((hVal2 O hO True hunit).2 trivial hxv))
  have hwa : ∀ i, w (z.val (a i)) ≤ 1 := by
    rintro (f | _ | _ | _)
    · exact (hLocal3 f.1 (hS f).1 (hS f).2).1
    · exact hx1.le
    · show w (z.val x⁻¹) ≤ 1
      rw [val_inv15 z hxA hXInvMem, map_inv₀, hx1, inv_one]
    · show w (z.val (logJacobianRatio D τ b x)⁻¹) ≤ 1
      rw [val_inv15 z hLiftMap2 hInvMemA6, map_inv₀, hRhoIneq, inv_one]
  obtain ⟨N', hN', hNPrimeNeZero2, k, hk⟩ := hWeightEq3 E (G^[7] g) _ S a small hFa hF2 hValuationSubring F z w hgen hwa
  rw [hs1, abs_nat_eq_one_of_factorial_eq_one w hna hfac hNPrimeNeZero2 (hNLeMul hN'), one_mul] at hk
  have hlt : w (z.val (small k)) < 1 := by
    show w (z.val
      (if w (z.val k) = 1 then logJacobianRatio D τ b k else if w (z.val k) < 1 then k else (k : E.K)⁻¹)) < 1
    split_ifs with h1 h2
    · exact (hLocal3 k.1 (hS k).1 (hS k).2).2 h1 hτ1
    · exact h2
    · rw [val_inv15 z (hA (i := 1) (by norm_num) (hS k).2) (hA (by norm_num) (hfi k)), map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1))
  exact absurd hk (not_le.2 hlt)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
