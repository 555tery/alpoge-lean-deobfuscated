/- Reading edition
Bounds the number of frame labels and uses monotonicity of polynomial and imported model
sizes to rescale uniform translation estimates.
-/

module
public import P.Arithmetic.S.SharpInequalityFromUniformModelBounds
public import P.Arithmetic.S.SpecialisedHeightTranslationBound
public import P.Arithmetic.F.FiniteGenericModelSpecializations
public import P.Arithmetic.C.ConstraintModelParameterSpecialization
public import P.Arithmetic.S.SmallRelationOrModelAssembly

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.UniformSelection.PolyNorms.RelationOrModelAssembly

def modelTranslationInputSize (b : ℕ) : ℕ := (3 * frameLabelCardBound b + 2) * (b + 1) ^ (b + 1) + 2 * frameLabelCardBound b + (b + 1) * b + 2 * b + 1

theorem Bounded2.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem BoundedCoeffPoly.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : BoundedCoeffPoly g q) (hg : g ≤ g') :
    BoundedCoeffPoly g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem BoundedModel.mono {γ Φ B : Type} {s : ℕ} {𝓜 : ImportedModel γ s Φ B} {g g' : ℕ} (h : BoundedModel g 𝓜) (hg : g ≤ g') :
    BoundedModel g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem card_incidence_le3 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (ModelCoefficientIndex Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (ModelCoefficientIndex Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem tangent_minor_bound_of_size : TangentMinorBoundOfSize modelTranslationInputSize := by
  intro ackermannBound2 dyadicThreshold hV d G hkLeG s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs hs2 hdb hX hOff2 hIndexJ hat ht hw hsum
  obtain ⟨𝒢, -, hBounded3, cover⟩ := finite_generic_model_family (FrameLabel d s S) S s b
  obtain ⟨𝓖, hCoverFamily, c, homogeneous_eq_span_variable_pow, hc⟩ := cover X 𝓜 hOff2
  have hsb : s ≤ b := hs2.trans hdb
  have hΦ : Fintype.card (FrameLabel d s S) ≤ frameLabelCardBound b := card_frame_label_le hdb hsb S
  have hB : Fintype.card S ≤ frameLabelCardBound b :=
    (Fintype.card_le_of_injective (fun β' : S => (treeAuxIndex β' 0 : FrameLabel d s S))
      fun _ _ h => by simpa [treeAuxIndex] using h).trans hΦ
  have hγ := card_incidence_le3 (FrameLabel d s S) S hsb hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ hsb)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * frameLabelCardBound b + 2) * (b + 1) ^ (b + 1) + 2 * frameLabelCardBound b + (b + 1) * b + 2 * b + 1 = modelTranslationInputSize b := rfl
  generalize (3 * frameLabelCardBound b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ modelTranslationInputSize b := by linarith [Nat.zero_le A, Nat.zero_le (frameLabelCardBound b)]
  have h₅ : b ^ 2 + 1 ≤ modelTranslationInputSize b := by linarith [Nat.zero_le A, Nat.zero_le (frameLabelCardBound b)]
  have hApprox := hV _ _ _ s 𝓖 b (modelTranslationInputSize b) m hs (hs.trans_le hsb) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((hBounded3 𝓖 hCoverFamily).mono h₄)
  have hN : 2 * (dyadicThreshold (modelTranslationInputSize b) m + dyadicThreshold (modelTranslationInputSize b) m * b ^ 2) ≤ 2 * rescaledThreshold modelTranslationInputSize dyadicThreshold b m :=
    Nat.mul_le_mul_left 2 <|
      calc dyadicThreshold (modelTranslationInputSize b) m + dyadicThreshold (modelTranslationInputSize b) m * b ^ 2 = dyadicThreshold (modelTranslationInputSize b) m * (b ^ 2 + 1) := by ring
        _ ≤ (dyadicThreshold (modelTranslationInputSize b) m + 1) * modelTranslationInputSize b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, diagonalEqualizer, hVanish13⟩ := TranslationBound.translation_bound_of_specialisation model_specialization_compatibility homogeneous_eq_span_variable_pow hc hX hApprox hN hIndexJ hat ht hw hsum
  exact ⟨H, H0, ⟨diagonalEqualizer.1.trans (hkLeG b), diagonalEqualizer.2⟩, hVanish13⟩

end ArithmeticCore.UniformSelection.Height4
