/- Reading edition
Constructs an initial rational pair with all coordinates free and applies the descent
hypothesis to obtain admissible extensions realizing prescribed rational values.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7
open Fintype (card)

private theorem bounded_mono47 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, bounded_mono47 h hb, hz⟩

private theorem ht_nonneg11 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem size_mono13 {X : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' := by
  have hX' : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => exceptional_mono h (hX'.size.1 j),
    fun l => exceptional_mono h (hX'.size.2.1 l), fun i => exceptional_mono h (hX'.size.2.2 i)⟩

private theorem coordinateHeightBound_mono {X : GaussianRayAgreement} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (hIndexJ : 0 ≤ J) (hX : X.CoordinateHeightBound g J) :
    X.CoordinateHeightBound g' J := by
  have hgStep : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hIndexJ
  exact ⟨fun l => (hX.1 l).trans hgStep, fun i => (hX.2 i).trans hgStep⟩

private theorem polynomialBound_anti {X : GaussianRayAgreement} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.SmallHeight N' J) : X.SmallHeight N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (ht_nonneg11 _)) (hX.2 k)⟩

private theorem exceptionalOrLowHeightRelation_mono {X : GaussianRayAgreement} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.ExceptionalOrSmallAuxPolynomial e r) :
    X.ExceptionalOrSmallAuxPolynomial e' r' := by
  rcases h with h | ⟨P, hP, hIndexWeightEq, hc, hz⟩
  · exact Or.inl (exceptional_mono he h)
  · exact Or.inr ⟨P, hP, hIndexWeightEq.trans he, fun α => (hc α).trans hr, hz⟩

private theorem admissible_extension_mono {G : ℕ → ℕ} {X : GaussianRayAgreement} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.HasAdmissibleRationalExtension G ω g₀ e₀ J) : X.HasAdmissibleRationalExtension G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem four_mul_add_four_le_iterate {H : ℕ → ℕ} (hH : Good H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def initialPairState (X : GaussianRayAgreement) (τ : Type) [Fintype τ] : SumProductState (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem initial_pair_state_size (X : GaussianRayAgreement) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (initialPairState X τ).Size2 g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [initialPairState] using h, fun _ => ⟨by simp [initialPairState], by simp [initialPairState]⟩,
    fun _ => ⟨by simp [initialPairState], by simp [initialPairState]⟩⟩

private theorem initial_rational_pair_above (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    RationalPairAbove X ω (initialPairState X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hWitness _ => funext fun l => hWitness l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hWitness _ => funext fun l => hWitness l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem rationalExtensionByDescent_holds : RationalExtensionReduction := by
  intro G H G' hIndexJ level X g J τ _ ω hτ hω hD
  have hH := hIndexJ.1
  have hJumpLe : ∀ b, jump2 H b ≤ G' b := fun b => by simpa using hIndexJ.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show Sized2 g X.toDerivationFrame X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, hEEq⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have hg4 : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.iterate_growth_le_tower (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.le_growth_iterate k E)
  have hIterLe7 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.le_growth_iterate k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.iterate_le_jump (by have := four_mul_add_four_le_iterate hH g; omega)).trans (hJumpLe g)
  have hDivBound : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      hEEq ▸ hH.val_add_le (hH.le_growth_iterate _ _) (hH.iterate_growth_le_tower le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.iterate_mono_step (k + 1) h₁).trans ((hH.iterate_le_jump ?_).trans (hJumpLe g'))
    have := four_mul_add_four_le_iterate hH g'
    omega
  have key : ∀ (k d : ℕ) (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.Size2 (H^[d] g) → RationalPairAbove X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.HasAdmissibleRationalExtension G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_growth_iterate d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (size_mono13 hgd hX) (coordinateHeightBound_mono hgd hJNonneg hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) hJNonneg)) hSd hA
          (hg4 d (by omega) 0) (polynomialBound_anti (hDivBound 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (exceptionalOrLowHeightRelation_mono (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left hJNonneg (by positivity) (by exact_mod_cast Nat.add_le_add_right (hIterLe7 0) 1)
      · exact admissible_extension_mono hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.le_growth_iterate d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (size_mono13 hgd hX) (coordinateHeightBound_mono hgd hJNonneg hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) hJNonneg)) hSd hA
          (hg4 d (by omega) (k + 1)) (polynomialBound_anti (hDivBound (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (exceptionalOrLowHeightRelation_mono (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left hJNonneg (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hIterLe7 (k + 1)) 1)
      · exact admissible_extension_mono hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (ht_nonneg11 _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (initialPairState X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [initialPairState]) (by omega) (initial_pair_state_size X τ (by simpa using (show X.m ≤ g by omega)))
    (initial_rational_pair_above X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (ht_nonneg11 _)) (hS.2 (X.j j))
  exact_mod_cast hDivBound _ (by omega)

end ArithmeticCore.V.Main7.SubstMap
