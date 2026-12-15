/- Reading edition
Shows the middle term of a sum certificate is unique up to equivalence, and builds a
realization family from a monotone chain of extremal profiles squeezed between P0 and
p·P0.
-/

module

public import P.PrimeCoordinates.D.DenseRealizationRestriction

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem sum_certificate_middle_unique {X Y Y' Z : EquivariantFiltrationPair a} (h : IsCompatibleDecomposition X Y Z)
    (h' : IsCompatibleDecomposition X Y' Z) : Eqv Y Y' :=
  ⟨h.cancel_left2.1.trans h'.cancel_left2.1.symm, h.cancel_left2.2.trans h'.cancel_left2.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem extremal_difference_pairing_eq {P R R' V V' : EquivariantFiltrationPair a} (hP : P.IsExtremal) (hR :
    R.IsExtremal) (hV : IsCompatibleDecomposition P V R)
    (hV' : IsCompatibleDecomposition P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : pairing4 V V' = pairing4 V V := by
  have hVSymm := (sum_certificate_compatible_left hV).symm
  have hVProp := sum_certificate_compatible_right hV
  have hRPrimeRelV : Compatible3 R' V := (hV.compatible_right_of_sum (sum_certificate_compatible_left hV').symm
      h.realizations_compatible).symm
  have h₁ := h.pairing_mono hVProp hRPrimeRelV
  have h₂ := h'.pairing_mono hRPrimeRelV (compatible_smul_left hV.1 _)
  have h₃ := extremal_pairing_bound hM hP hR hVSymm
  have h₄ := pairing_sum_eq_add hV (compatible_refl P) hV.1.symm
  have h₅ := hV.pairing4 hVSymm hVProp.symm
  have h₆ := hV.pairing4 hV.1 (compatible_refl V)
  have h₇ := hV'.pairing4 hV.1 (hV'.compatible_right_of_sum hV.1 hRPrimeRelV)
  rw [pairing_smul_left, NNReal.coe_natCast] at h₂
  rw [pairing_comm2 V R] at h₅
  rw [pairing_comm2 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem exists_subquotient_orderHom {X P₀ : EquivariantFiltrationPair a} {lo : ℝ} {D : Set ℝ} (Q : ℝ →
    EquivariantFiltrationPair a) (hP : P₀.IsExtremal)
    (baseCompat : Compatible3 P₀ X) (base : ∀ t ∈ D, Compatible3 (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, Compatible3 (Q s) (Q t))
    (hPreservesExtremal : ∀ t ∈ D, (Q t).IsExtremal) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (ControlData X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → IsCompatibleDecomposition P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hCrossCompat : ∀ s ∈ D, ∀ t ∈ D, Compatible3 (V s) (Q t) := fun s hs t ht =>
    (hV s hs).compatible_right_of_sum (ge t ht).realizations_compatible (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    baseCompat := baseCompat
    base := fun t ht => compatible_smul_left ((hV t ht).compatible_right_of_sum baseCompat (base t ht)) _
    compatZero := fun t ht => compatible_smul_left (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).compatible_right_of_sum (hV s hs).1 (hCrossCompat s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, sum_certificate_difference (hV s hs) (hV t ht) hW⟩ _
    trace_zero_on_real_span := fun s hs t ht h => by
      simp only [pairing_smul_left, pairing_smul_right]
      rw [extremal_difference_pairing_eq hM hP (hPreservesExtremal s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := sum_certificate_middle_unique (bot t ht h ▸ hV t ht) (sum_certificate_zero_smul_right (compatible_refl P₀))
      simp [pairing_smul_left, pairing_smul_right, pairing_congr_eqv h₁ h₁]
    top := fun t ht h => by
      have h₀ := is_sum_smul_add P₀ 1 ((p : ℝ≥0) - 1)
      rw [EquivariantFiltrationPair.one_smul3, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := eqv_smul (sum_certificate_middle_unique (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hc, EquivariantFiltrationPair.one_smul3] at h₁
    sum := fun t ht => by
      rw [EquivariantFiltrationPair.smul_smul2, mul_inv_cancel₀ hc, EquivariantFiltrationPair.one_smul3]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
