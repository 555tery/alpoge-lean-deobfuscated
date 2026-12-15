/- Reading edition
Shows how automorphisms over L(t) move elements between nested fields and preserve the
scale shift. Symmetric points transport the agreement set, which yields independent
sections for the combined norm on paired bases.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.B.BlockPairBasis

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.BlockPairBasis

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem galois_conj_mem_of_le {N N' : FiniteIntermediateField L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem algEquiv_apply_eq_of_mem {N' : FiniteIntermediateField L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem scaleShift_congr_of_agree {N N' : FiniteIntermediateField L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : NormalizedPlace L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    symmetricScale N σ b' = symmetricScale N σ b := by
  have hu : b'.positiveOrderInf N = b.positiveOrderInf N := by
    unfold NormalizedPlace.positiveOrderInf
    congr 1
    ext s
    constructor <;> rintro ⟨hs, w, hw, hl⟩ <;> refine ⟨hs, w, hw, ?_⟩
    · rwa [h w (hN hw)] at hl
    · rwa [h w (hN hw)]
  have hc : (∀ c ∈ N.1, b'.1 (σ c) = b'.1 c) ↔ ∀ c ∈ N.1, b.1 (σ c) = b.1 c := by
    constructor <;> intro H c hc
    · rw [← h _ (hσ c hc), ← h _ (hN hc)]
      exact H c hc
    · rw [h _ (hσ c hc), h _ (hN hc)]
      exact H c hc
  unfold symmetricScale
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem conj_mem_agreeSet_of_symmetry {N N' : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : NormalizedPlace L t → V → ℝ≥0}
    {ν' : NormalizedPlace L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (hSemiconj : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (hjProp : LinearIndependent Ω (j ∘ e)) (hν : IsGaloisEquivariantNormFamily N' ν e) (hν' : IsGaloisEquivariantNormFamily N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : NormalizedPlace L t} (hm : b.IsPullbackBy γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ graphBallUnion N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ graphBallUnion N σ j ν ν' e b := by
  have hAgree : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, algEquiv_apply_eq_of_mem γ hc]
  have hScale6 := scaleShift_congr_of_agree σ hN hσ hAgree
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [graphBallUnion, intermediateFieldSpan, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← hScale6]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := coeff_eq_of_sum_smul_eq2 he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hSemiconj _ _
    have hyx : y = fun i => σ (x i) := coeff_eq_of_sum_smul_eq2 hjProp (hy.trans hjs)
    have hxFamily : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => algEquiv_apply_eq_of_mem γ (hN (hxFamily i))
    have hGammaY : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact algEquiv_apply_eq_of_mem γ (hσ _ (hxFamily i))
    simp only [hγx, hGammaY]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem independent_sections_of_pair {N N' : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : NormalizedPlace L t → V → ℝ≥0}
    {ν' : NormalizedPlace L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (hSemiconj : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (hjProp : LinearIndependent Ω (j ∘ e)) (hν : IsGaloisEquivariantNormFamily N' ν e) (hν' : IsGaloisEquivariantNormFamily N' ν' (j ∘ e))
    (hSpan : ∀ b, Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e) :
    IsGaloisEquivariantNormFamily N' (pairTensorNorm N σ j ν ν' e) (blockPairTuple j e) := by
  have hsub : ∀ b, graphBallUnion N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (blockPairTuple j e)) :=
    fun b p hp => by
      rw [span_blockPairTuple, ← hSpan b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • blockPairTuple j e i ∈ Submodule.span Ω (graphBallUnion N σ j ν ν' e b) := fun b a => by
    rw [hSpan b, ← span_blockPairTuple]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hDist8 : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : NormalizedPlace L t), b.IsPullbackBy γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • blockPairTuple j e i ∈ graphBallUnion N σ j ν ν' e b' →
        ∑ i, γ (a i) • blockPairTuple j e i ∈ graphBallUnion N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [sum_smul_blockPairTuple] at ha ⊢
    exact conj_mem_agreeSet_of_symmetry hN hσ hSemiconj he hjProp hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : NormalizedPlace L t), b.IsPullbackBy γ b' → ∀ a : Fin (r + r) → Ω,
      pairTensorNorm N σ j ν ν' e b (∑ i, γ (a i) • blockPairTuple j e i) ≤
        pairTensorNorm N σ j ν ν' e b' (∑ i, a i • blockPairTuple j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := linearIndependent_blockPairTuple he hjProp
      have h3 := hDist8 γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := twisted_height_le_of_conjugate (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.IsPullbackBy γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • blockPairTuple j e i = ∑ i, a i • blockPairTuple j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (pairTensorNorm N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end ArithmeticCore.ValuedFunctionFields.Pair.BlockPairBasis
