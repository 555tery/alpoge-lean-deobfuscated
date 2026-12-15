/- Reading edition
Compare the public definitions with their counterparts in the proof library for Height
Conjecture.
-/

import Statements.HeightConjecture
import P.AbelianHeights.A.AbelianHeightAndReductionStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace HeightConjectureEquiv
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toStatementAbelianVariety {F : Type} [Field F] (A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.toAlgebra2, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.ArithmeticCore.AbelianHeights2.Neron2.ImportedSmoothModel (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev toStatementSmoothModel {L : Type} [Field L] {A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.ArithmeticCore.AbelianHeights2.Neron2.ImportedSmoothModel A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (toStatementAbelianVariety A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.algInst2, N.generic2, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel K (toA A).functionField2 (toA A).dim := (toM m :)

abbrev toStatementTopFormModel {K : Type} [Field K] {A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 K}
    (m : _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel K A.functionField2 A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (toStatementAbelianVariety A).functionField (toStatementAbelianVariety A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, toStatementAbelianVariety (toA A) = A) ∧
    ∀ A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F, toA (toStatementAbelianVariety A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_eq :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.ArithmeticCore.AbelianHeights2.IsCompositum2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.ArithmeticCore.AbelianHeights2.AbelianVariety2.IsInertiaAt2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.ArithmeticCore.AbelianHeights2.Neron2.RegularOn2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.ArithmeticCore.AbelianHeights2.Neron2.IsSmoothPlace2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.ArithmeticCore.AbelianHeights2.Neron2.smoothMultipliers2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.ArithmeticCore.AbelianHeights2.Neron2.Eventually2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.splitTorus2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.IsTorus2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem semiabelian_condition_iff {k : Type} [Field k] (G : _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.GroupScheme2 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.IsSemiabelian2 G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toStatementAbelianVariety B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.GroupScheme2 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.HasSemiabelianComponent2 G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (semiabelian_condition_iff G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (semiabelian_condition_iff G₀).2 h₂⟩

theorem semiabelian_reduction_to_proof {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.HasSemiabelianReduction2 (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem semiabelian_reduction_to_statement {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 k}
    (N : _root_.ArithmeticCore.AbelianHeights2.Neron2.ImportedSmoothModel A R) (h : _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.HasSemiabelianReduction2 N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (toStatementSmoothModel N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.StableHeightWith2 C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (toStatementAbelianVariety A) S hS (toStatementTopFormModel m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem stable_neron_height_with_iff (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.ArithmeticCore.AbelianHeights2.Dual.NeronIdealHeightBound C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toStatementAbelianVariety A) S hS (toStatementTopFormModel m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toStatementAbelianVariety A') alg hc (toStatementSmoothModel N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.DegreeIsStable2 := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toStatementAbelianVariety A) (toStatementTopFormModel m) b (toStatementAbelianVariety A') alg hm hc (toStatementSmoothModel G) (toStatementSmoothModel N) (semiabelian_reduction_to_statement G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toStatementSmoothModel x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (semiabelian_reduction_to_proof G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.SlopeSharp2 := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toStatementAbelianVariety A, S, toStatementTopFormModel m, H⟩

theorem all_varieties_in_families_iff : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.ArithmeticCore.AbelianHeights2.Dual.AllVarietiesOccurInFamilies2 := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toStatementAbelianVariety A)
    exact ⟨hS, toF m, hm, fun m' => H (toStatementTopFormModel m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, toStatementTopFormModel m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.StableHeightWith2 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.ArithmeticCore.AbelianHeights2.Dual.NeronIdealHeightBound (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.DegreeIsStable2 ∧ _root_.ArithmeticCore.AbelianHeights2.ArtinSchreier.SlopeSharp2 ∧
    _root_.ArithmeticCore.AbelianHeights2.Dual.AllVarietiesOccurInFamilies2) :=
  and_congr (height _) (and_congr (stable_neron_height_with_iff _) (and_congr degree (and_congr slope all_varieties_in_families_iff)))

end HeightConjectureEquiv
end
