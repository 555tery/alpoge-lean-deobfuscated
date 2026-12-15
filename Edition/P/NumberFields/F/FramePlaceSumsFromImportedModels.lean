/- Reading edition
Combines imported model estimates with polynomial size and height comparisons to derive
the place sum relation for derivation frames.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.F.FrameSpecializationAndDeterminantSigns

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Derivations2
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.Vojta (Good Lift Bounded2 ImportedModelSize AlgOfSize2 IndependentParameterField)
open ArithmeticCore.V.Vojta.Field (Sized2 IsAdmissible8)
open Fintype (card)

private theorem bounded_mono229 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, bounded_mono229 hb hg, hx⟩

private theorem has_small_aux_polynomial_mono12 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') : HasBoundedRelation e' r t :=
  let ⟨H, hH, hIndexWeightEq, hHeight, homogeneousEvaluation⟩ := h
  ⟨H, hH, hIndexWeightEq.trans he, hHeight, homogeneousEvaluation⟩

private theorem imported_model_size_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ImportedModel γ s Φ B}
    {g g' : ℕ} (h : ImportedModelSize g 𝓜) (hg : g ≤ g') : ImportedModelSize g' 𝓜 :=
  ⟨h.1.trans hg, bounded_mono229 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => bounded_mono229 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => bounded_mono229 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => bounded_mono229 (h.2.2.2.2 β) hg⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem add_two_sq_le_growth3 {G : ℕ → ℕ} (hG : Good G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem le_growth29 {G : ℕ → ℕ} (hG : Good G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (add_two_sq_le_growth3 hG m)

private theorem iterate_mono_index {G : ℕ → ℕ} (hG : Good G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact le_growth29 hG _)

private theorem iterate_le_lift_of_le_ninety_nine {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (iterate_mono_index hL.1 hk b).trans (hL.2 b)

private theorem aeval_sum_elim_eq_eval_params_vars {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = evaluationHom2 c x f := rfl

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_mul_of_one_le_mul_of_mul_le3 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem chart_transfer_of_model_and_gate : FrameRelationOfImportedModel := by
  intro hSL G G' hL additionLawsExistIff model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hXi5 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, hDetProd, hVarthetaSize, hvs, fiberSumTensor, hcomplete, hdl, hW, heAux, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hXi5 hξ
  choose node perm hπ using hfr
  let E : IndependentParameterField := IndependentParameterField.mk X.K τ y hS.indep
  have hGrowth24 : Vojta.Size2.ArithmeticSizeBounds G := additionLawsExistIff.1
  have independence : Vojta.Size2.QuotientClosure G := additionLawsExistIff.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (evaluationHom2 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let xiValues : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let derivValues : Finset X.K := Finset.univ.image fun β => logJacobianDet X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ xiValues ∪ derivValues
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => iterate_mono_index hG hk g
  have hNBound := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at hNBound hN1
  have hinv : AlgOfSize2 (G (G g)) y (evaluationHom2 c X.T 𝓜.dl)⁻¹ := by
    refine (independence E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, bounded_one _, hDetProd.2.1, by rw [aeval_sum_elim_eq_eval_params_vars]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact alg_of_size_mono2 (hS.size.1 j) (le_growth29 hG g)
      · exact alg_of_size_mono2 (hS.size.2.2 i) (le_growth29 hG g)
    · rw [aeval_sum_elim_eq_eval_params_vars, aeval_sum_elim_eq_eval_params_vars, map_one, mul_inv_cancel₀ hdl]
  have hJac : ∀ β, AlgOfSize2 (G^[3] g) y (logJacobianDet X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.twistedBlock (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases logDerivDet_perm_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact alg_of_size_mono2 (hGrowth24 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : logJacobianDet X.D (ξ β) = -(v (𝓜.twistedBlock (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (hGrowth24 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (hGrowth24 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, AlgOfSize2 (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, xiValues, derivValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact alg_of_size_mono2 (hS.size.1 j) hNBound
    · exact alg_of_size_mono2 (hS.size.2.2 i) hNBound
    · exact alg_of_size_mono2 hVarthetaSize hN1
    · exact alg_of_size_mono2 hinv (by simpa using hN2)
    · exact alg_of_size_mono2 (hvs f) hN1
    · exact alg_of_size_mono2 (hXi5 p.1 p.2) hNBound
    · exact hJac β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : xiValues.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : derivValues.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ xiValues) derivValues
    have secondVolume := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) xiValues
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := hDetProd.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (le_growth29 hG g)) (hsg.trans (le_growth29 hG g))
    have hgLe := le_growth29 hG g
    have hsq := add_two_sq_le_growth3 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ xiValues ∪ derivValues).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (iterate_le_lift_of_le_ninety_nine hL (by norm_num) g),
    fun x hx => alg_of_size_mono2 (hsize x hx) (iterate_le_lift_of_le_ninety_nine hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc hCoeffBound3 hMulBound a b hsum
  have hg1LeG : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast le_growth29 hG g₁
  have hDeltaNonneg : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hDeltaPos : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right hg1LeG hDeltaNonneg.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (differenceChartEquations c) (G g₁) δ C hs fiberSumTensor hcomplete
    (imported_model_size_mono hDetProd (hG.1 hg₁)) hDeltaPos (hC.trans hg1LeG)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have hPowLe : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := add_two_sq_le_growth3 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := le_growth29 hG g₂
      nlinarith
    have h3 := iterate_le_lift_of_le_ninety_nine hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have hRhoPos : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have hOneLeMul2 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowLe) hRhoPos.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have hComparisonStep : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have hInvMem18 : (evaluationHom2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have hWitness : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have hAAux6 : ∀ β, logJacobianDet X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, derivValues])
  obtain ⟨hLogDerivMem, hComp16⟩ := mem_and_val_eval_params_and_vars z c X.T hc hT 𝓜.dl
  have hlAux3 : evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hComp16]
    intro h0
    have h1 := mem_and_val_mul z hLogDerivMem hInvMem18
    rw [mul_inv_cancel₀ hdl, val_one2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hPreserved : VanishesOnIdeal (differenceChartEquations c) (z.val ∘ c) := by
    intro f hf
    rw [← (aeval_mem_and_val_aeval28 z c hc f).2, (RingHom.mem_ker).1 hf, val_zero2]
  have hW' : evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hComparisonStep 𝓜.W).2, hW, val_zero2]
  have hElim3 : ∀ f, evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hComp16, ← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hComparisonStep (𝓜.el f)).2, ← heAux f, Function.comp_apply,
      mem_and_val_mul z hLogDerivMem (hWitness f)]
  have hj : ∀ β, (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = z.val (logJacobianDet X.D (ξ β)) ∨
      (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = -z.val (logJacobianDet X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases logDerivDet_perm_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← mem_and_val_mul z (hWitness _) (hAAux6 β), h1, val_one2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg2 z (hAAux6 β), ← mem_and_val_mul z (hWitness _) (neg_mem (hAAux6 β)), h1, val_one2]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have hInfPlace : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hFinPlace : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hCompare : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : placeLogSum (fun β => (z.val (v (𝓜.twistedBlock β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  have hTotalBound2 := ((hSL F).2 (G' g₂))
  have hDiscStep : logDegreeDiscScale (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((hSL F).2 (G (G g₁ + g₂))).2.2 (G' g₂) hPowLe).trans
      (le_mul_of_one_le_mul_of_mul_le3 hRhoPos.le (by linarith [hTotalBound2.1]) hOneLeMul2 (by rw [← hTotalBound2.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hDiscStep hPreserved
    (fun j => le_mul_of_one_le_mul_of_mul_le3 hRhoPos.le (ht_nonneg _) hOneLeMul2 (hCoeffBound3 j)) (hMulBound _ (by simp [𝒢, A₃]))
    (fun f => hMulBound _ (by simp [𝒢, A₄])) hlAux3 hW' hElim3 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine has_small_aux_polynomial_mono12 hrel (he.trans ?_)
  have h2 := iterate_le_lift_of_le_ninety_nine hL (k := 2) (by norm_num) g₁
  simpa using h2

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
