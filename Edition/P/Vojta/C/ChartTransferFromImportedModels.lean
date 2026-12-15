/- Reading edition
Combines imported model bounds and a transfer hypothesis with growth and height estimates
to establish chart transfer for a lifted growth function.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
import P.Vojta.F.FrameSpecializationAndDeterminantSigns

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Derivations2
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem lt_apply2 (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem sq_add_two_le_apply (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem iterate_le_iterate5 (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (lt_apply2 hG _).le

private theorem growth_three_iterates_le_lift (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (iterate_le_iterate5 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem growth_two_iterates_le_lift3 (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (iterate_le_iterate5 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem growth_add_le_three_iterates (hG : Good G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := sq_add_two_le_apply hG (G b)
  have h2 := hG.1 h
  have h3 := lt_apply2 hG b
  nlinarith

end Bounds

section SelectionBounds

private theorem bounded_mono65 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem univariateCoefficientBound_mono3 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : UnivariateCoefficientBound a q) : UnivariateCoefficientBound b q :=
  ⟨hq.1.trans h, fun k => bounded_mono65 h (hq.2 k)⟩

private theorem algOfSize_mono22 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, bounded_mono65 h hb, h0⟩

private theorem importedModelSize_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ImportedModel γ s Φ B} (hM : ImportedModelSize a 𝓜) : ImportedModelSize b 𝓜 :=
  ⟨hM.1.trans h, bounded_mono65 h hM.2.1, univariateCoefficientBound_mono3 h hM.2.2.1,
    fun f => univariateCoefficientBound_mono3 h (hM.2.2.2.1 f), fun β => bounded_mono65 h (hM.2.2.2.2 β)⟩

private theorem hasSmallAuxPolynomial_mono3 {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : HasBoundedRelation a r t) : HasBoundedRelation b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem aeval_sum_elim_eq_eval_split {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = evaluationHom2 c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end SelectionBounds

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem le_mul_of_one_le_mul_bound {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (hIndexJ : b * x ≤ J) : x ≤ ρ * J := by
  have hRhoPos : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) hRhoPos) hx,
    mul_le_mul_of_nonneg_left hIndexJ hRhoPos]

theorem chart_transfer_of_model_and_gate : FrameRelationOfImportedModel := by
  intro G G' hGG' additionLawsExistIff model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ hInvSize
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, hBounded3, hComparisonStep, hWitness, fiberSumTensor, hcomplete, hdl, hW, heAux, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ hInvSize
  choose node perm hπ using hfr
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := lt_apply2 hG g
  have hg1 := lt_apply2 hG (G g)
  have hg2 := lt_apply2 hG (G (G g))
  have hJac : ∀ β, logJacobianDet X.D (ξ β) = (v (𝓜.twistedBlock (node β)))⁻¹ ∨
      logJacobianDet X.D (ξ β) = -(v (𝓜.twistedBlock (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases logDerivDet_perm_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have hInvSize2 : AlgOfSize2 (G (G g)) y (evaluationHom2 c X.T 𝓜.dl)⁻¹ := by
    refine (additionLawsExistIff.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, bounded_one _, hBounded3.2.1, by rwa [aeval_sum_elim_eq_eval_split], ?_⟩
    · rcases l with j | i
      · exact algOfSize_mono22 hg0.le (hS.size.1 j)
      · exact algOfSize_mono22 hg0.le (hS.size.2.2 i)
    · rw [aeval_sum_elim_eq_eval_split, map_one, mul_inv_cancel₀ hdl]
  have hEvalSize : ∀ β, AlgOfSize2 (G (G (G g))) y (logJacobianDet X.D (ξ β)) := by
    intro β
    have hi := (additionLawsExistIff.1 E (G g) _ _ (hWitness (𝓜.twistedBlock (node β))) (hWitness (𝓜.twistedBlock (node β)))).2.2.2.1
    rcases hJac β with h | h <;> rw [h]
    · exact algOfSize_mono22 hg2.le hi
    · exact (additionLawsExistIff.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (evaluationHom2 c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => logJacobianDet X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := hBounded3.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have hFirstProduct := sq_add_two_le_apply hG g
    have hSecondProduct := sq_add_two_le_apply hG (G g)
    have hDeltaLe4 := growth_two_iterates_le_lift3 hGG' g
    nlinarith
  have hInd2 : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → AlgOfSize2 a y x → AlgOfSize2 (G' g) y x :=
    fun h hx => algOfSize_mono22 (h.trans (growth_three_iterates_le_lift hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, AlgOfSize2 (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact hInd2 (by omega) (hS.size.1 j)
    · exact hInd2 (by omega) (hS.size.2.2 i)
    · cases t
      · exact hInd2 (by omega) hInvSize2
      · exact hInd2 (by omega) hComparisonStep
    · exact hInd2 (by omega) (hWitness f)
    · exact hInd2 (by omega) (hξ β i)
    · exact hInd2 le_rfl (hEvalSize β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc hCoeffBound3 hNodeMem2 a b hsum =>
    ?_⟩
  have hDeltaPos : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hgGrowth : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (differenceChartEquations c) (G g + g₁) δ C hs fiberSumTensor hcomplete
    (importedModelSize_mono (by omega) hBounded3) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have hRhoLe4 : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx hIndexJ =>
    le_mul_of_one_le_mul_bound hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (growth_add_le_three_iterates hG (by omega : g ≤ g₂)).trans (growth_three_iterates_le_lift hGG' g₂)) hIndexJ
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have hThetaMem13 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (evaluationHom2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have hvAux7 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, logJacobianDet X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨hLogDerivMem, hComp16⟩ := mem_and_val_eval_params_and_vars z c X.T hc hT 𝓜.dl
  have hlAux3 : evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hComp16]
    intro h0
    have h1 := mem_and_val_mul z hLogDerivMem hinv
    rw [mul_inv_cancel₀ hdl, val_one2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hPreserved : VanishesOnIdeal (differenceChartEquations c) (z.val ∘ c) := by
    intro f hf
    rw [← (aeval_mem_and_val_aeval28 z c hc f).2, (RingHom.mem_ker).1 hf, val_zero2]
  have hW' : evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hThetaMem13 𝓜.W).2, hW, val_zero2]
  have hElim3 : ∀ f, evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hComp16, ← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hThetaMem13 (𝓜.el f)).2, ← heAux f, Function.comp_apply,
      mem_and_val_mul z hLogDerivMem (hvAux7 f)]
  have hj : ∀ β, (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = z.val (logJacobianDet X.D (ξ β)) ∨
      (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = -z.val (logJacobianDet X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases logDerivDet_perm_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← mem_and_val_mul z (hvAux7 _) (hL β), h1, val_one2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg2 z (hL β), ← mem_and_val_mul z (hvAux7 _) (neg_mem (hL β)), h1, val_one2]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = w (z.val (logJacobianDet X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have hInfPlace : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hFinPlace : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hCompare : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : placeLogSum (fun β => (z.val (v (𝓜.twistedBlock β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold placeLogSum
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [hInfPlace]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [hFinPlace]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hCompare p (b p)).1 h1) h2
      · exact absurd ((hCompare p (b p)).2 h2) h1
      · rfl
  refine hasSmallAuxPolynomial_mono3 (he.trans ((growth_add_le_three_iterates hG hg₁).trans (growth_three_iterates_le_lift hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (hRhoLe4 (one_add_log_abs_discr_nonneg F) hdisc) hPreserved (fun j => hRhoLe4 (ht_nonneg _) (hCoeffBound3 j))
    (hNodeMem2 _ (hm (.inr (.inr (.inl true)))))
    (fun f => hNodeMem2 _ (hm (.inr (.inr (.inr (.inl f)))))) hlAux3 hW' hElim3 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end ArithmeticCore.V.Vojta.Field
