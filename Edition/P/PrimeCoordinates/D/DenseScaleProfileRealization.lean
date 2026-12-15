/- Reading edition
Defines compatible approximations on a dense set of scales and constructs a profile
realization over an algebraically closed field when the ambient mass is one.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
public import P.PrimeCoordinates.T.ThreePointCrossPairing
import P.PrimeCoordinates.E.ExtremalFiltrationConstruction
import P.PrimeCoordinates.F.FoldedPullbackProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair
structure DenseScaleApproximation (X : EquivariantFiltrationPair a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → EquivariantFiltrationPair a
  scaledRelation : ∀ l ∈ Λ, IsExtremalWitness (l • X) (P l)
  base : ∀ l ∈ Λ, Compatible3 X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, Compatible3 (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l → Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem DenseScaleApproximation.exists_subquotient_orderHom [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (P : DenseScaleApproximation X) {l₀ : ℝ≥0}
    (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (FiltrationIntegration.ControlData X (P.P l₀) l₀ {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  classical
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (l₀ : ℝ) < p * l₀ := by exact_mod_cast lt_mul_of_one_lt_left hpos hp
  let Q : ℝ → EquivariantFiltrationPair a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have hCases : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}, (t ≤ l₀ ∧ Q t = P.P l₀) ∨
      (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      ∃ l ∈ P.Λ, t = l ∧ l₀ < l ∧ l < p * l₀ ∧ Q t = P.P l := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, ite_eq_left h₁⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, (ite_eq_right h₁).trans (ite_eq_left h₂)⟩)
    obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans (not_le.1 h₁).le⟩, rfl⟩
    refine .inr (.inr ⟨l, by simpa [h₁, h₂] using ht, rfl, by exact_mod_cast not_le.1 h₁,
      by exact_mod_cast not_le.1 h₂, ?_⟩)
    simp only [Q, h₁, h₂, ite_false, Real.toNNReal_coe]
  have hCompat : ∀ {W}, (∀ l ∈ P.Λ, Compatible3 (P.P l) W) → ∀ t ∈ _, Compatible3 (Q t) W := fun h t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hCases t ht <;> rw [e]
    exacts [h _ h₀, FiltrationIntegration.compatible_smul_left (h _ h₀) _, h l hl]
  have hpP : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by simpa only [EquivariantFiltrationPair.one_smul3] using smul_le_smul_of_le (P.P l₀) hp.le
  have ge : ∀ t ∈ _, Le (P.P l₀) (Q t) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hCases t ht <;> rw [e]
    exacts [Le.refl2 _, hpP, (P.mono _ h₀ l hl hpos h₁ h₂).1]
  have le : ∀ t ∈ _, Le (Q t) ((p : ℝ≥0) • P.P l₀) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hCases t ht <;> rw [e]
    exacts [hpP, Le.refl2 _, (P.mono _ h₀ l hl hpos h₁ h₂).2]
  have hle := fun l hl => (P.scaledRelation l hl).le hM
  have hBase := P.base _ h₀
  refine FiltrationIntegration.exists_subquotient_orderHom hM Q (P.scaledRelation _ h₀).hPreservesExtremal hBase.symm (hCompat fun l hl => (P.base l hl).symm)
    (fun s hs t ht => hCompat (fun l hl => (hCompat (fun l' hl' => P.compat l' hl' l hl) t ht).symm) s hs)
    (fun t ht => ?_) ge le (fun s hs t ht h => ?_) (fun t _ h => ite_eq_left h.le)
    (fun t _ h => (ite_eq_right (hlt.trans_le h).not_ge).trans (ite_eq_left h)) (fun t ht => ?_) fun t ht h => ?_
  · obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hCases t ht <;> rw [e]
    exacts [(P.scaledRelation _ h₀).hPreservesExtremal, by simpa using (P.scaledRelation _ h₀).hPreservesExtremal.smul_zpow_p hM 1, (P.scaledRelation l hl).hPreservesExtremal]
  · obtain ⟨-, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hCases s hs
    · exact e ▸ ge t ht
    · rw [e, show Q t = _ from (ite_eq_right (hlt.trans_le (h₁.trans h)).not_ge).trans (ite_eq_left (h₁.trans h))]
      exact Le.refl2 _
    obtain ⟨h₃, -⟩ | ⟨-, e'⟩ | ⟨l', hl', rfl, h₃, h₄, e'⟩ := hCases t ht
    · exact absurd (h.trans h₃) (by exact_mod_cast h₁.not_ge)
    · exact e' ▸ le _ hs
    rw [e, e']
    rcases (NNReal.coe_le_coe.1 h).eq_or_lt with rfl | h
    · exact Le.refl2 _
    · exact (P.mono l hl l' hl' (hpos.trans h₁) h (h₄.trans (mul_lt_mul_of_pos_left h₁ (zero_lt_one.trans hp)))).1
  · obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hCases t ht <;> rw [e]
    · exact (smul_le_smul_of_le X (Real.toNNReal_le_iff_le_coe.2 ((min_le_left _ _).trans h₁))).trans (hle _ h₀).1
        (FiltrationIntegration.compatible_smul_left hBase _)
    · have := (hle _ h₀).1.smul p
      rwa [EquivariantFiltrationPair.smul_smul2, ← Real.toNNReal_coe (r := p * l₀), NNReal.coe_mul, NNReal.coe_natCast,
        ← min_eq_right h₁] at this
    · rw [min_eq_left (by exact_mod_cast h₂.le), Real.toNNReal_coe]
      exact (hle l hl).1
  · have key : ∀ l ∈ P.Λ, Le (P.P l) ((p * (l : ℝ)).toNNReal • X) := fun l hl => by
      have := (hle l hl).2
      rwa [EquivariantFiltrationPair.smul_smul2, ← Real.toNNReal_coe (r := p * l), NNReal.coe_mul, NNReal.coe_natCast] at this
    obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hCases t ht <;> rw [e]
    · exact le_antisymm h h₁ ▸ key _ h₀
    · have := (hle _ h₀).2.smul p
      rw [EquivariantFiltrationPair.smul_smul2, EquivariantFiltrationPair.smul_smul2] at this
      refine this.trans (smul_le_smul_of_le X ?_) (hBase.symm.smul _ _)
      rw [Real.le_toNNReal_iff_coe_le (mul_nonneg p.cast_nonneg (l₀.2.trans h))]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ p.cast_nonneg
    · exact key l hl

theorem DenseScaleApproximation.coordinateTransport [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (P : DenseScaleApproximation X) :
    Nonempty (ProfileRealization X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.exists_subquotient_orderHom hM h₀ (zero_lt_one.trans h₁)
  have hD : Dense {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ} := fun t => by
    rcases le_total t l₀ with h | h
    · exact subset_closure (.inl h)
    · obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans h⟩, rfl⟩
      exact map_mem_closure NNReal.continuous_coe (P.dense l) fun x hx => .inr (.inr (by simpa using hx))
  obtain ⟨S⟩ := R.nonempty_spec_of_dense_restrictions hM hD (P.scaledRelation _ h₀).hPreservesExtremal
  exact S.coordinateTransport (by exact_mod_cast h₁) (by exact_mod_cast h₂) hM

end AuxiliaryTheory.PrimeCoordinates
