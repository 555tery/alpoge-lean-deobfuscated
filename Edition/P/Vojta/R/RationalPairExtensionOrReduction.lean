/- Reading edition
Combines extension and reduction hypotheses with iterated growth estimates and coefficient
height inequalities to establish the rational pair descent step.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

private theorem bounded_mono48 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono48 h hb, hz⟩

private theorem pair_state_size_mono {σ : Type} {S : SumProductState σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Size2 g) : S.Size2 g' :=
  ⟨hS.1.trans h, fun j => bounded_mono48 h (hS.2.1 j), fun i => bounded_mono48 h (hS.2.2 i)⟩

private theorem specialization_size_mono {X : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => exceptional_mono h (hX.size.1 j), fun l => exceptional_mono h (hX.size.2.1 l),
    fun i => exceptional_mono h (hX.size.2.2 i)⟩

private theorem coordinateHeightBound_mono2 {X : GaussianRayAgreement} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (hIndexJ : 0 ≤ J) (hX : X.CoordinateHeightBound g J) :
    X.CoordinateHeightBound g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hIndexJ
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem exceptionalOrLowHeightRelation_mono {X : GaussianRayAgreement} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.ExceptionalOrSmallAuxPolynomial e r) :
    X.ExceptionalOrSmallAuxPolynomial e' r' := by
  unfold GaussianRayAgreement.ExceptionalOrSmallAuxPolynomial at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (exceptional_mono he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem ht_nonneg11 (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem scaled_height_sum_le_div {q e m N J s : ℝ} (hN : 0 < N) (hAbsNormNeZero : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have hIndexJ : 0 ≤ J := hN.le.trans hAbsNormNeZero
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add hAbsNormNeZero hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA hIndexJ
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def tripleIterate (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem triple_iterates_monotone {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : Monotone (tripleIterate G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [tripleIterate, Function.iterate_succ_apply']
    exact hG.le_growth_iterate 3 _

private theorem shifted_iterates_le_jump {G : ℕ → ℕ} (hG : Good G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (tripleIterate G g i + d) ≤ jump2 G (g + d) := by
  refine hG.iterate_growth_bound2 (x := fun j => tripleIterate G g j + d) ?_ (hG.le_growth_iterate 99 (g + d)) fun j _ => ?_
  · have := hG.add_le_iterate 97 (g + d)
    omega
  · simp only [tripleIterate, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.le_growth_iterate 3 _)
    exact hG.up (j := 99) (hG.val_add_le h₁ h₂) (by norm_num)

theorem extension_or_reduction_assembly : RationalPairDescentOfExtensionAndReduction := by
  intro G G' hIndexJ hDiscrAux hIH4 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' hQuadLower hc
  have hG := hIndexJ.1
  have hJ' : ∀ b, jump2 G b ≤ G' b := fun b => by simpa using hIndexJ.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hJNonneg : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans hQuadLower.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.lowerTail (g + d)).trans_le ((hG.le_jump _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have hUpper : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (ht_nonneg11 _)).trans (hc k)
  suffices key : ∀ m i (S₁ : SumProductState (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.Size2 (tripleIterate G g i) → RationalPairAbove X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.ExceptionalOrSmallAuxPolynomial (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.HasAdmissibleRationalExtension G ω g (G' g) J ∨
        ∃ (S' : SumProductState (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G' g) ∧ RationalPairAbove X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := tripleIterate G g i with hsDef2
  have hgs : g ≤ s := triple_iterates_monotone hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := shifted_iterates_le_jump hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with hbDef2
  have hbg : G^[99] b ≤ G' (g + d) := (shifted_iterates_le_jump hG d (by omega)).trans (hJ' _)
  have hsb : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : tripleIterate G g (i + 1) = G (G (G s)) := by
    simp only [tripleIterate, hsDef2, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.iterate_growth_le_tower (i := 3) le_rfl hsb
  have hGOne : G s ≤ G' g := (hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have hGSq : G (G s) ≤ G' g := (hG.iterate_growth_le_tower (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have hGCube : G (G (G s)) ≤ G' g := (hG.iterate_growth_le_tower (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have hgLe : g ≤ G s := hgs.trans (hG.lowerTail s).le
  have hDivBound : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.iterate_growth_le_tower (i := 1) (j := 1) le_rfl hsb
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.le_growth_iterate 1 b)
    exact (hG.up (hG.growth_le_step (hG.val_add_le h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have hCardBound6 : card S₁.γ ≤ s := hS₁.1
  have hProdBound : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.lowerTail b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.val_prod_le_add h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.val_prod_le_add h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.val_add_le (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.lowerTail _).le
  obtain ⟨X', ε, hadj, hX', hcAux3, hLowerBound16, hExit⟩ :=
    hDiscrAux X s τ ω S₁ c₁ (specialization_size_mono hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases hEvent : X'.ExceptionalOrSmallAuxPolynomial (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, hgLe, hGOne, hX', coordinateHeightBound_mono2 hgLe hJNonneg (hLowerBound16 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, hEvent⟩)
    · exact (Nat.cast_le.mpr (hDivBound.trans le_rfl)).trans hQuadLower.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast hDivBound
      rcases hcAux3 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (ht_nonneg11 _)).trans   (hQuadLower.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (ht_nonneg11 _)).trans   (hc k₀)
  have hnx := hIH4 X (G (G s)) τ ω S₁ c₁ hXs (pair_state_size_mono (hG.le_growth_iterate 2 s) hS₁) hA₁
  have hsize' : ∀ S' : SumProductState (Fin X.s ⊕ τ), S'.Size2 (G (G (G s))) → S'.Size2 (G' g) := fun S' h =>
    pair_state_size_mono hGCube h
  rcases hExit _ _ hEvent with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (exceptionalOrLowHeightRelation_mono hGSq ?_ hX₁)
      refine scaled_height_sum_le_div hN hQuadLower.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast hProdBound
    rcases hT' with hlt | ⟨hTEq, hStrictUpper⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact hUpper k₀
    · refine ih S'.U.card (hm ▸ hStrictUpper) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (hTEq.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have hDivEq2 : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left hJNonneg (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (exceptionalOrLowHeightRelation_mono hGSq hDivEq2 hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact hUpper k₀
      · have hqPos2 : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans hDivEq2) hqPos2.le
          _ = J := by field_simp

end ArithmeticCore.V.Main7.SubstMap
