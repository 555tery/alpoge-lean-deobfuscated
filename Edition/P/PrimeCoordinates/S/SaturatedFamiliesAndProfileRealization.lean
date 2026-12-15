/- Reading edition
Constructs compatible families closed under nonnegative rational sums and extremal
witnesses, then uses witness order bounds to obtain an affine extension admitting a
profile realization.
-/

module

public import P.PrimeCoordinates.H.HalfBoundStepFiberExistence
public import P.PrimeCoordinates.E.ExtremalPairOrderAndStarSplitting
public import P.PrimeCoordinates.D.DenseScaleProfileRealization
public import P.PrimeCoordinates.A.AffineCompatibleWeightedSystems
import P.PrimeCoordinates.C.CompatibleSequenceLimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
theorem exists_saturated_compatible_family (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (X' : EquivariantFiltrationPair O'.a)
        (𝒟 : Set (EquivariantFiltrationPair O'.a)), d.AffineCompatible X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible3 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsCompatibleDecomposition ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsExtremalWitness Y P := by
  obtain ⟨τ, hτ⟩ := CompatibleExtension.exists_enumeration_infinitely_often
  obtain ⟨Ω, d, Y, hY2, compat, done⟩ := CompatibleExtension.exists_compatible_sequence_realizing O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, hY2, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : CompatibleExtension.ExtensionRequirement Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : CompatibleExtension.ExtensionRequirement Y n (.adj i)) hn⟩
private theorem dense_range_nnrat_cast : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (hM : M.mass2 = 1) {X Y P P' : EquivariantFiltrationPair a}
include hM
private theorem extremal_witness_congr_left (h : IsExtremalWitness X P) (e : Eqv X Y) : IsExtremalWitness Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.hPreservesExtremal, by rw [← e.S hM, h.eq, importedHeightGapProof,
      importedHeightGapProof, e.coordinateSetoid]⟩
private theorem smul_witness_le_of_scale_eq {l l' c c' : ℝ≥0} (h : IsExtremalWitness (l • X) P) (h' :
    IsExtremalWitness (l' • X) P') (hc : Compatible3 P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [EquivariantFiltrationPair.smul_smul2, EquivariantFiltrationPair.smul_smul2, mul_assoc, e] at h₁
  rw [EquivariantFiltrationPair.smul_smul2] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem witness_order_bounds_of_scale_gap {l l' : ℝ≥0} (h : IsExtremalWitness (l • X) P) (h' :
    IsExtremalWitness (l' • X) P') (hc : Compatible3 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantFiltrationPair a, IsCompatibleDecomposition ((s : ℝ≥0) • P) ((t :
        ℝ≥0) • P') Y ∧ IsExtremalWitness Y Q ∧
      Compatible3 P Q ∧ Compatible3 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hLPrimePos : 0 < l' := h0.trans h₁
  have right : ∀ {W}, Compatible3 P W → Compatible3 ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [EquivariantFiltrationPair.one_smul3] using hW.smul p 1
  constructor
  · refine le_of_smul_le_of_saturated_extremals hM h'.hPreservesExtremal h.hPreservesExtremal hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [EquivariantFiltrationPair.one_smul3] using smul_witness_le_of_scale_eq hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine le_of_smul_le_of_saturated_extremals hM ((extremal_smul_p_iff hM).2 h.hPreservesExtremal) h'.hPreservesExtremal
      (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [EquivariantFiltrationPair.smul_smul2]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div hLPrimePos]
    · exact smul_witness_le_of_scale_eq hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_of_saturated_family {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (hM : M.mass2 =
    1) {X : EquivariantFiltrationPair a} {𝒟 : Set (EquivariantFiltrationPair a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compatible3 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsCompatibleDecomposition ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsExtremalWitness Y P) : Nonempty (DenseScaleApproximation X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → IsExtremalWitness (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, hPCompat⟩ := hP W hW
      have e := is_sum_smul_add X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => extremal_witness_congr_left hM hPCompat ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem hPCompat using ex
  refine ⟨⟨Set.range NNRat.cast, dense_range_nnrat_cast, P, hPCompat, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine witness_order_bounds_of_scale_gap hM (hPCompat l hl) (hPCompat l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, hQWitness⟩ := hP W hW
  exact ⟨W, Q, sum, hQWitness, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem exists_affine_profile_realization (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) :
    ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (X' : EquivariantFiltrationPair O'.a),
        d.AffineCompatible X X' ∧ Nonempty (ProfileRealization X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := exists_saturated_compatible_family O X
  obtain ⟨P⟩ := nonempty_of_saturated_family O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.coordinateTransport O'.one⟩

end AuxiliaryTheory.PrimeCoordinates
