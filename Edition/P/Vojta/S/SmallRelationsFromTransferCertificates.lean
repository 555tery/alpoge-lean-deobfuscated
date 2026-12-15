/- Reading edition
Combines height estimates and place sum comparisons with a transfer certificate to obtain
bounded-degree polynomial relations with small coefficients among specialized
transcendence basis elements.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height Module StatementData MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_of_mem5 (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold RationalPoint2.val; simp [h]

private lemma val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem5 z (zero_mem _)]; exact map_zero z.φ

private lemma val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem5 z (one_mem _)]; exact map_one z.φ

private lemma val_ne_zero_of_unit2 (z : RationalPoint2 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_of_mem5 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma logJacobianDet_eq_logJacobian2 (P : Pair) (u : Fin P.n → P.K) : logJacobianDet P.shiftDerivation u = P.logJacobian2 u := by
  rw [logJacobianDet, Pair.logJacobian2, ← Matrix.det_transpose]; rfl

private lemma top_fg (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.auxProof]⟩

private lemma place_log_sum_one_of_is_empty {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : placeLogSum (fun _ => (1 : F)) u a b = 0 := by
  simp [placeLogSum]

private lemma log_discr_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma coordinate_height_le_scale (coordinate : HeightProductStatement) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : RationalPoint2 P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ scale_transfer_props P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, val_one2]
  unfold ht scale_transfer_props
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev NondegenerateIndices (P : Pair) (𝒰 : Frames2 P) (X : DerivationFrame) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // logJacobianDet X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma exists_vanishing_aux_polynomial (𝒟 : Set ℕ) (gate : TransferCertificate 𝒟) (P : Pair) (𝒰 : Frames2 P) (X : DerivationFrame)
    (ι : P.K →+* X.K) [Fintype (NondegenerateIndices P 𝒰 X ι)] :
    ∃ extraSet Gg : Finset X.K, (∀ y ∈ extraSet, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : RationalPoint2 X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ extraSet, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ placeLogSum (fun β : NondegenerateIndices P 𝒰 X ι => z.val (logJacobianDet X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J hIndexJ _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : NondegenerateIndices P 𝒰 X ι => z.val (logJacobianDet X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [logJacobianDet, Matrix.det_isEmpty, val_one2]
    rw [h1, place_log_sum_one_of_is_empty] at hle
    have hdPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ hdPos) hIndexJ))
  · obtain ⟨extraSet, Gg, hGate2, -, -, hg⟩ := gate X hs (NondegenerateIndices P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨extraSet, Gg, hGate2, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem small_relation_of_transfer : SmallRelationFromTransfer := by
  intro independence coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨hG7, C0, hCNonneg, hRBound⟩ := independence P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.auxProof]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, hContractionData, -, -, hcon⟩ := contraction X P.K (top_fg P) ι P.n P.shiftDerivation T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [logJacobianDet_eq_logJacobian2]; exact 𝒰.jacobian_det_ne_zero2 a)
  obtain ⟨extraSet, Gg, hGate2, hg⟩ := exists_vanishing_aux_polynomial 𝒟 gate P 𝒰 X ι
  obtain ⟨hOneLe11, C1, hOneLe2, hR1⟩ := independence X.K γ c (Sc ∪ extraSet) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [hContractionData f h, hGate2 f h])
  obtain ⟨G2, hTwoLeC, hCTwoLe, hSqBound⟩ := independence X.K (γ ⊕ 𝒰.Index2) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨generatedGroup, hSwap3, hGammaPow⟩ : ∃ generatedGroup : Finset P.K, (∀ β i, 𝒰.u β i ∈ generatedGroup) ∧ ∀ β, P.logJacobian2 (𝒰.u β) ∈ generatedGroup :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.logJacobian2 (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.logJacobian2 (𝒰.u β))
        (Finset.mem_univ β))⟩
  set gammaSize : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + gammaSize)
  have hA : 0 ≤ A := mul_nonneg hOneLe2 (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (hTwoLeC * (1 + gammaSize + Fintype.card 𝒰.Index2 * (C0 * (P.M + 2))))
  refine ⟨hG7 ∪ generatedGroup ∪ generatedGroup.image (·⁻¹), Gc ∪ Gg ∪ hOneLe11 ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨bigConst2, hSizeBound6, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, hRhoPos, hRhoIneq, hRhoEstimate, hRhoBound16⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ bigConst2 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (bigConst2 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos hSizeBound6 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, hRhoPos, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG hMapCompat hcst hNoPair
  obtain ⟨hdisc, a, b, hab⟩ := hNoPair
  have hGAux : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have hgGrowth : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have hGOne : ∀ g ∈ hOneLe11, g ∈ z.A := fun g h => hG g (by simp [h])
  have hGSq : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have hGNonneg : ∀ g ∈ hG7, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have hVal2 : ∀ y ∈ generatedGroup, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => val_ne_zero_of_unit2 z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := scale_transfer_props P z₀ with hSymbolDef
  have hdPos : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hRhoAux5 : 1 ≤ ρ * s0 := le_trans (by linarith [log_discr_nonneg F]) hdisc
  have hsPosPrime : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos hRhoPos.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right hRhoIneq hsPosPrime.le; linarith
  have hSumLe3 : ∑ j, ht (z.val (c j)) ≤ gammaSize * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = gammaSize * (ρ * s0) := by simp [gammaSize]
  have hS1 : ∀ f ∈ Sc ∪ extraSet, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z hGOne f hf
      _ ≤ C1 * ((1 + gammaSize) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) hOneLe2
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (NondegenerateIndices P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.logJacobian2 (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (logJacobianDet X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z hGAux).1 (fun β => hVal2 _ (hGammaPow β) (𝒰.jacobian_det_ne_zero2 β))
    (fun β i => hVal2 _ (hSwap3 β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', hNonzero, h1, h3⟩ := (hcon F z hGAux).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (logJacobianDet P.shiftDerivation (𝒰.u β))) = z₀.val (P.logJacobian2 (𝒰.u β)) := by
        rw [logJacobianDet_eq_logJacobian2]; exact hMapCompat (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => hNonzero (by rw [h0, val_zero2])⟩,
        fun i' => ⟨e' i', hMapCompat (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [hSymbolDef, scale_transfer_props, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) hRhoAux5
    have e3 : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have hEstimate12 : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e3 hsPosPrime.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ placeLogSum (fun β : NondegenerateIndices P 𝒰 X ι => z.val (logJacobianDet X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK hdPos.le
    linarith
  have hLiftMap2 : 0 ≤ ρ * A := mul_nonneg hRhoPos.le hA
  have hRhoLe7 : ρ ≤ bigConst2 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ bigConst2 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right hRhoLe7 hsPosPrime.le)
  have hHtBound2 : ∀ y ∈ extraSet, ht (z.val y) ≤ bigConst2 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ bigConst2 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 hsPosPrime.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => coordinate_height_le_scale coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have hGenAux2 : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          hRBound F z₀ hGNonneg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) hCNonneg
      _ = C0 * (P.M + 2) * s0 := by ring
  have hC4 : ∀ g ∈ Gg, ht (z.val g) ≤ hTwoLeC * (1 + gammaSize + Fintype.card 𝒰.Index2 * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := hSqBound F z hGSq g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.Index2, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.Index2 * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.Index2, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [hMapCompat i]; exact hGenAux2 i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ gammaSize * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right hRhoIneq hsPosPrime.le
        have hNotMem7 : 0 ≤ gammaSize := by positivity
        exact hSumLe3.trans (mul_le_mul_of_nonneg_left (by linarith) hNotMem7)
      calc ht (z.val g) ≤ hTwoLeC * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.Index2, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ hTwoLeC * ((1 + gammaSize + Fintype.card 𝒰.Index2 * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) hCTwoLe
        _ = _ := by ring
  exact hgd F hF z s0 hsPosPrime hgGrowth hD hHtBound2 hC4 a' b' hfin

end ArithmeticCore.V.SmallHeight
