/- Reading edition
Shows invariance survives dropping the last frame vector and that comparable points share
scale parameters, producing a divisor bounding last coordinates of small vectors by
covolume differences.
-/

import P.Arithmetic.L.LastVectorScalingFactor

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SmallSections

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem independent_sections_castSucc {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : IsGaloisEquivariantNormFamily N ν e) : IsGaloisEquivariantNormFamily N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem scale_parameter_eq_of_mutually_comparable2 {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem exists_divisor_bounding_last_coeff (heightFacts : NormScalingInvarianceAll) (hC : FunctionFieldInputs) (hS : AdelicSubspaceRestricts) (hB : AdelicDegreeOfBasis) (hb : FunctionFieldBase L t)
    (hM : MeanValueAxioms L t) (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : IsGaloisEquivariantNormFamily N ν e) (ha : HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : Divisor2 L N.1, 0 ≤ D.indexWeight ∧
      (D.indexWeight : ℝ) ≤ finrank L⟮t⟯ N.1 * (avgLogCovolume ν (.span Ω (Set.range e)) -
        avgLogCovolume ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ riemannRochSpace2 L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with hePrimeDef
  obtain ⟨hApproxCtl, π, hsurj, hAgreement, hValEq, hsum, -⟩ := hM.slot_optional_label_card_le N
  have := hApproxCtl
  have hloc : ∀ b : NormalizedPlace L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < determinantNorm Ω (ν b) e' ∧
      determinantNorm Ω (ν b) e = determinantNorm Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    exists_last_vector_scaling (heightFacts Ω V V b.1).sub (heightFacts Ω V V b.1).change2 e he (ha.1 b)
  choose β hBetaPos3 hvPos hvol hLow4 hMainAux using hloc
  have hScaleLe : ∀ b b', NormalizedPlace.MutuallyComparable N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := hMainAux b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hePrimeDef]
    rw [sum_snoc_smul, h4, one_smul] at h2
    have h5 := hLow4 b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have hBetaEq : ∀ b b', NormalizedPlace.MutuallyComparable N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (hScaleLe b b' hs) (hScaleLe b' b fun a ha => (hs a ha).symm)
  have hBetaLe : ∀ b, β b ≤ 1 := by
    intro b
    have h := hLow4 b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have hNonneg30 : ∀ b, 0 ≤ size2 (β b) := fun b => by
    rw [← neg_log_one]
    exact neg_log_le_of_le (hBetaPos3 b) (hBetaLe b)
  have hκ : ∀ b, size2 (β b) = size2 (determinantNorm Ω (ν b) e) - size2 (determinantNorm Ω (ν b) e') := by
    intro b
    rw [hvol b, neg_log_mul (hvPos b).ne' (hBetaPos3 b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : HasGaloisOrthonormalBasis ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have heBound2 : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have hBEval2 := hB L Ω t hb V V V ν n e' ha' heBound2
  have hSimple : IsAdmissiblePlaceFunction fun b => size2 (β b) := by
    rw [funext hκ]
    exact IsAdmissiblePlaceFunction.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 hBEval2.1
  have hIntegralZero : mean2 (fun b => size2 (β b)) =
      avgLogCovolume ν (Submodule.span Ω (Set.range e)) - avgLogCovolume ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, hBEval2.2.1]
    exact hM.linear2.sub2 hM.both hBe.1 hBEval2.1
  set modifiedWeights := Function.surjInv hsurj with hInvDef2
  have hbData : ∀ P, π (modifiedWeights P) = P := Function.surjInv_eq hsurj
  set normalizedValue : Place5 L N.1 → ℝ := fun P => size2 (β (modifiedWeights P)) / (modifiedWeights P).positiveOrderInf N with hBetaDef3
  have hfin : (Function.support normalizedValue).Finite := by
    obtain ⟨-, haLe4⟩ := hSimple
    obtain ⟨s, hs⟩ := hM.finite N _ haLe4
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have hNonzero : size2 (β (modifiedWeights P)) ≠ 0 := fun h0 => hP (by simp [hBetaDef3, h0])
    rcases hs (modifiedWeights P) with h0 | ⟨b', hb', hsb⟩
    · exact absurd h0 hNonzero
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((hAgreement _ _).2 hsb).symm.trans (hbData P)⟩
  set ψ : Place5 L N.1 →₀ ℝ := Finsupp.ofSupportFinite normalizedValue hfin with hPsiEq
  have hψ : ∀ P, ψ P = size2 (β (modifiedWeights P)) / (modifiedWeights P).positiveOrderInf N := fun P => rfl
  have hu : ∀ b : NormalizedPlace L t, 0 < b.positiveOrderInf N := fun b => (hM.exists_local_uniformizer_pow_factorization N b).1
  have hPsiNonneg2 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (hNonneg30 _) (hu _).le
  have hFiberSum : ∀ b, size2 (β b) = ψ (π b) * b.positiveOrderInf N := by
    intro b
    have hs' : NormalizedPlace.MutuallyComparable N (modifiedWeights (π b)) b := (hAgreement _ _).1 (hbData (π b))
    rw [hψ, hBetaEq _ _ hs', scale_parameter_eq_of_mutually_comparable2 hs', div_mul_cancel₀ _ (hu b).ne']
  have hPsiSum : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (avgLogCovolume ν (Submodule.span Ω (Set.range e)) - avgLogCovolume ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.positiveOrderInf N) = fun b => size2 (β b) := funext fun b => (hFiberSum b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, hIntegralZero] at h
    rw [h]
    field_simp
  set D : Divisor2 L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with hDDef
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold Divisor2.indexWeight
    rw [hDDef, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (hPsiNonneg2 P)
  · unfold Divisor2.indexWeight
    rw [hDDef, Finsupp.sum_mapRange_index (fun _ => rfl), ← hPsiSum]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.spaceMono L N.1 D x]
    intro P
    simp only [hDDef, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (modifiedWeights P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (hLow4 (modifiedWeights P) y x).trans (hy (modifiedWeights P))
    have h0 : 0 ≤ size2 (β (modifiedWeights P)) + size2 ((modifiedWeights P).1 (x : Ω)) := by
      rw [← neg_log_mul (hBetaPos3 _).ne' hxb.ne', ← neg_log_one]
      exact neg_log_le_of_le (mul_pos (hBetaPos3 _) hxb) hlb
    have ho := hValEq (modifiedWeights P) x
    rw [hbData P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end ArithmeticCore.ValuedFunctionFields.SmallSections
