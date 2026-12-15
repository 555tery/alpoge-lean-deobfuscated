/- Reading edition
Controls changes in Gram pairings and defects under pushforward, then uses approximate
additivity to bound a projective-plane expression by a squared filtration norm plus an
explicit error.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldProjectiveFiltrationsAndJets
public import P.PrimeCoordinates.P.ProjectiveLineActionsAndGramIdentities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace VectorJetEstimates

section ImportedGeneralCase
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_pushforward_box_sq_le (d : FiniteRankModel.DimensionPreservingMap M N) (x y : M.F) :
    dist (d.toFiltration3 (x ⊞₂ y)) (d.toFiltration3 x ⊞₂ d.toFiltration3 y) ^ 2 ≤ 2 * (pairing2 (d.toFiltration3 x) (d.toFiltration3 y) - pairing2 x y) := by
  have self (u v : M.F) : pairing2 (u ⊞₂ v) u = norm2 u ^ 2 + pairing2 u v := by
    rw [pairing2, dist_comm, dist_self_box, normOf_box_sq]; ring
  have h₁ := gram_le_gram_toFiltration d (x ⊞₂ y) x
  have h₂ := gram_le_gram_toFiltration d (x ⊞₂ y) y
  have h₃ := inner_box_left_of_compatible (d.toFiltration3 (x ⊞₂ y)) (d.toFiltration3 x) (d.toFiltration3 y)
  rw [self] at h₁
  rw [box_comm x, self, box_comm y, inner_comm y] at h₂
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, norm_toFiltration, norm_toFiltration, norm_toFiltration, normOf_box_sq]
  linarith
variable (c : CellDecomposition M) {x x' : M.F} (hx : Filtration2.CancelsOnSteps c.z c.z' x) (hx' : Filtration2.CancelsOnSteps c.z c.z' x') (y : M.F)
include hx
theorem gram_le_pushforward_gram : pairing2 y x ≤ pairing2 (c.pushforward2.toFiltration3 y) x := by
  simpa only [pushforward_eq_of_cancels_on_steps c hx] using gram_le_gram_toFiltration c.pushforward2 y x
include hx'
theorem defect_pushforward_le : sectionMassDefect x x' (c.pushforward2.toFiltration3 y) ≤ sectionMassDefect x x' y := by
  rw [sectionMassDefect, sectionMassDefect]; linarith [gram_le_pushforward_gram c hx y, gram_le_pushforward_gram c hx' y]
omit hx in
theorem pushforward_gram_le_add_defect (of_equiv2 : Filtration2.IsOpposite x x') : pairing2 (c.pushforward2.toFiltration3 y) x ≤ pairing2 y x + sectionMassDefect x x' y := by
  rw [sectionMassDefect]; linarith [gram_le_pushforward_gram c hx' y, of_equiv2.inner_add_inner_nonpos (c.pushforward2.toFiltration3 y)]
end ImportedGeneralCase

structure InvariantCancellingPair (X : EquivariantFiltrationPair a) (c : CellDecomposition M) : Prop where
  inv : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z'
  eval_pairing_cancels : ∀ i ≤ 1, Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i)
namespace InvariantCancellingPair
variable {X : EquivariantFiltrationPair a} {c : CellDecomposition M} (h : InvariantCancellingPair X c) {η : ℝ} (Φ : EquivariantFamilyData X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem action_pushforward_comm (g : finitaryGL p) (y : M.F) :
    a.toFiltration3 (reindexHom p succEmbedding g) (c.pushforward2.toFiltration3 y) = c.pushforward2.toFiltration3 (a.toFiltration3 (reindexHom p succEmbedding g) y) :=
  pushforward_filtration_map c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem cancels_on_steps_le_two (i : ℕ) (hi : i ≤ 2) : Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.eval_pairing_cancels i (by omega)
  have swap : reindexHom p succEmbedding (swapCoords p 0 1) = swapCoords p 1 2 := reindexHom_swapCoords succEmbedding 0 1
  obtain ⟨hz, hz'⟩ := h.inv (swapCoords p 0 1)
  have hf := swap_action_f X 1 2 1
  have hh := swap_action_h X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(mapFiltration_cancelsOnSteps_iff _ _).2 (h.eval_pairing_cancels 1 le_rfl).1, (mapFiltration_cancelsOnSteps_iff _ _).2 (h.eval_pairing_cancels 1 le_rfl).2⟩
theorem admissibleMultiplicityFamilies (i : ℕ) (hi : i ≤ 2) : sectionMassDefect (X.f i) (X.h i) (c.pushforward2.toFiltration3 Φ.H₀) ≤ η :=
  (defect_pushforward_le c (h.cancels_on_steps_le_two i hi).1 (h.cancels_on_steps_le_two i hi).2 _).trans (Φ.admissibleMultiplicityFamilies i hi)
theorem vectorJet_gram_sum_error_le : |pairing2 (c.pushforward2.toFiltration3 Φ.H₀) (X.f 0) + pairing2 (c.pushforward2.toFiltration3 Φ.H₀) (X.f 1) - (p + 1) * norm2 (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.eval_pairing_cancels 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.eval_pairing_cancels 1 le_rfl
  have of_equiv2 : Filtration2.IsOpposite (X.f 1) (X.h 1) := X.filtration_compatible (admissible_coordForm 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.compatibility
  rw [abs_le]
  constructor <;> linarith [gram_le_pushforward_gram c f₀ Φ.H₀, gram_le_pushforward_gram c f₁ Φ.H₀, pushforward_gram_le_add_defect c h₀ Φ.H₀ X.of_equiv2,
    pushforward_gram_le_add_defect c h₁ Φ.H₀ of_equiv2, Φ.admissibleMultiplicityFamilies 0 (by omega), Φ.admissibleMultiplicityFamilies 1 (by omega)]
omit h in
theorem line_defect_and_norm_bounds (s) : sectionMassDefect (X.f 0) (X.h 0) (Φ.H (projectiveVector s)) ≤ η ∧ norm2 (Φ.H (projectiveVector s)) ≤ norm2 X.vectorStarAtInfinity + η := by
  obtain ⟨g, hg⟩ := exists_map_basis_zero_standard_line s
  rw [← hg, ← Φ.G_equivariant g _ (e_ne_zero2 0)]
  refine ⟨?_, by rw [GroupAction2.toFiltration3, norm_mapFiltration]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← shift_action_f_zero X g, ← shift_action_h_zero X g]
  simpa only [sectionMassDefect, GroupAction2.toFiltration3, gram_mapFiltration] using Φ.admissibleMultiplicityFamilies 0 (by omega)
theorem dist_pushforward_line_box_le {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.pushforward2.toFiltration3 (Φ.H (projectiveVector s) ⊞₂ t • X.h 0)) (c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.eval_pairing_cancels 0 zero_le_one
  have box := dist_pushforward_box_sq_le c.pushforward2 (Φ.H (projectiveVector s)) (t • X.h 0)
  have hPhiBound := pushforward_gram_le_add_defect c f₀ (Φ.H (projectiveVector s)) ((box_comm _ _).trans X.of_equiv2)
  have hMean2 := (line_defect_and_norm_bounds Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [toFiltration_smul, pushforward_eq_of_cancels_on_steps c h₀, inner_smul_right2, inner_smul_right2] at box
  rw [sectionMassDefect] at hPhiBound hMean2
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem importedPlaneHeightTheorem (hM : M.mass2 = 1) : (p ^ 2 + p + 1) * (X.doubleLowerThreshold - p * norm2 (X.f 0) ^ 2) ≤
    projectiveStarNorm (fun s => c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.importedPlaneHeightTheorem
  set T := projectiveStarNorm fun s => Φ.H (projectiveVector s) ⊞₂ t • X.h 0
  set T' := projectiveStarNorm fun s => c.pushforward2.toFiltration3 (Φ.H (projectiveVector s)) ⊞₂ t • X.h 0
  have hTUpper : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (projectiveStarNorm_le_map hM c.pushforward2 _).trans ((fiber_norm_le_add_sum_dist _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.dist_pushforward_line_box_le Φ ht s).trans_eq (sum_const_prime_projective_line _)
  have label (s) : norm2 (Φ.H (projectiveVector s) ⊞₂ t • X.h 0) ≤ norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0) := by
    have := dist_box_eq_of_compatible (Φ.H (projectiveVector s)) (t • X.h 0) 0 0
    rw [box_zero, ← norm2, ← norm2, ← norm2, normOf_smul, X.norm_H_eq (admissible_coordForm 0)] at this
    linarith [(line_defect_and_norm_bounds Φ s).2, mul_le_of_le_one_left (normOf_nonneg (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0)) :=
    (fiber_norm_le_sum_norm _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (sum_const_prime_projective_line _))
  have hT : 0 ≤ T := normOf_nonneg _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left hTUpper hT, sq_nonneg (T - T')]
end InvariantCancellingPair

theorem pushforward_hom_compatibility (c : CellDecomposition M) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {n n' : N.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ hφ x)) (y : M.F) :
    pairing2 (FiniteRankModel.mapFiltration φ hφ y) n ≤ pairing2 (FiniteRankModel.mapFiltration φ hφ (c.pushforward2.toFiltration3 y)) n := by
  obtain ⟨c', hz, hz'⟩ := pushforward_map_compatibility c φ hφ
  rw [pushforward_filtration_map c φ hφ c' hz hz']
  exact gram_le_pushforward_gram c' (cancelsOnSteps_swap_opposite_pairs c'.of_equiv2 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem eventually_le_of_continuous_zero {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end VectorJetEstimates
end AuxiliaryTheory.PrimeCoordinates
