/- Reading edition
Shows that a specialization of a bounded pair is either exceptional or has height
controlled by the height of section values, using algebraic independence of section
ratios.
-/

module
public import P.Arithmetic.S.SpecializationHomomorphismRules

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ParameterHeightAssembly
open StatementData MvPolynomial NumberField Module Height ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

private def independentFamilyOfPair (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem bounded_mono150 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 e Q) (he : e ≤ e') :
    Bounded2 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem exceptional_mono {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono150 hb he, hz⟩

private theorem bounded_one {σ : Type} (e : ℕ) : Bounded2 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem pairBounded_mono2 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : PairBounded2 g P T)
    (hg : g ≤ g') : PairBounded2 g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => exceptional_mono (h.2.2.1 b) hg, fun j => bounded_mono150 (h.2.2.2 j) hg⟩

private theorem n_le_and_M_succ_le {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : PairBounded2 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  simp only [RationalPoint2.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem exceptional_or_height_le_sections {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G)
    (hH : Lang2.PolynomialSectionHeightBound G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : PairBounded2 g P T) (hσ : ∀ l, AlgOfSize2 g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G^[8] g) (P.x ∘ T) z) :
    Exceptional2 (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := n_le_and_M_succ_le hP
  have hSigmaInvAlg : AlgOfSize2 (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (independentFamilyOfPair P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have hDivBound : ∀ l, AlgOfSize2 (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (independentFamilyOfPair P T hP.2.1) (G g) _ _ (exceptional_mono (hσ l) (hG.le_growth_iterate 1 g)) hSigmaInvAlg).2.1
  have hFrameCond : (independentFamilyOfPair P T hP.2.1).StructuralData (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => exceptional_mono (hP.2.2.1 b) (hG.le_growth_iterate 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.le_growth_iterate 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.le_growth_iterate 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.auxProof]
    exact IntermediateField.mem_top
  have hquot : ∀ l, QuotOfSize2 (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (independentFamilyOfPair P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) hFrameCond (hDivBound l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.le_growth_iterate 3 g
  obtain ⟨p, q, hpq, hMainBound⟩ := hH (G (G (G g))) P T σ (pairBounded_mono2 hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.growth_le_step (hG.growth_le_step (hG.growth_le_step (hG.growth_le_step
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (exceptional_mono (hP.2.2.1 b) (hG.le_growth_iterate 8 g))
  have hSigmaAux4 : ∀ l, σ l ∈ z.A := fun l => hz _ (exceptional_mono (hσ l) (hG.le_growth_iterate 8 g))
  rcases hMainBound F (z.val ∘ P.x) (specialises_val z hxA) with hE | hle
  · exact Or.inl (exceptional_mono hE h4)
  right
  have hScale17 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have hZeroTerm : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← val_aeval3 z hxA, ← (hpq l).2, hq, zero_mul, val_zero2]
        rfl
      rw [hZeroTerm, logHeight_zero]
      exact hScale17
    · have hqEq : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : AlgOfSize2 (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (independentFamilyOfPair P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => exceptional_mono (hP.2.2.1 b) (hG.le_growth_iterate      4 g))
          ⟨p 0, 1, (hpq 0).1, bounded_one _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have hSigmaInvAlgLarge : AlgOfSize2 (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        exceptional_mono hSigmaInvAlg (hG.iterate_growth_le_tower (i := 1)              (j := 5) (by norm_num) le_rfl)
      have hSixth4 : AlgOfSize2 (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [hqEq]
        exact (hS.1 (independentFamilyOfPair P T hP.2.1) _ _ _ hp0 hSigmaInvAlgLarge).2.1
      have hInvBound5 : AlgOfSize2 (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (independentFamilyOfPair P T hP.2.1) _ _ _ hSixth4 hSixth4).2.2.2.1
      have hProduct : q ∈ z.A := hz _ (exceptional_mono hSixth4     (hG.iterate_growth_le_tower (i := 6) (j := 8) (by norm_num) le_rfl))
      have hValGtOneA : q⁻¹ ∈ z.A := hz _ (exceptional_mono hInvBound5   (hG.iterate_growth_le_tower (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (val_inv_and_val_ne_zero z hProduct hValGtOneA hq).2
      have hSmulCompat : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← val_aeval3 z hxA, ← (hpq l).2, mem_and_val_mul z hProduct (hSigmaAux4 l)]
        rfl
      rw [hSmulCompat, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end ArithmeticCore.Complete2.ParameterHeightAssembly
