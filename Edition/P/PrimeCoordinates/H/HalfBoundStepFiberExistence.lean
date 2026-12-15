/- Reading edition
Derives a Pythagorean inequality in a CAT(0) cone and extends compatible filtration pairs
to obtain a step fiber with squared norm of the shifted point at most S²/2.
-/

module

public import P.PrimeCoordinates.S.StepFiberGramComparison
public import P.PrimeCoordinates.U.UltralimitsOfApproximateStepFibers
public import P.PrimeCoordinates.U.UniversalOppositesAndStepFiberBounds
public import P.PrimeCoordinates.S.SupportPointEquivariantExtension
public import P.PrimeCoordinates.S.StepFiberNormIdentities
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas
import P.PrimeCoordinates.E.EquivariantEmbeddingInvariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
private theorem norm_sq_add_le_of_obtuse {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ u w : X}
    (hu : norm2 u ^ 2 ≤ pairing2 σ u) (hw : norm2 w ^ 2 ≤ pairing2 σ w) (h : pairing2 u w ≤ 0) : norm2 u ^ 2 + norm2 w ^ 2 ≤ norm2 σ ^ 2 := by
  have h₁ := inner_box_left_of_compatible σ u w
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm σ (u ⊞₂ w))
  have h₃ := normOf_box_sq u w
  nlinarith [sq_nonneg (norm2 σ - norm2 (u ⊞₂ w))]
open EmbeddingTransfer in
theorem exists_stepFiber_halfBound {valuationRing4 O₁ : AdmissibleData K (finitaryGL p)} (j : EquivariantEmbedding valuationRing4.a O₁.a) (hc : HasUniversalOppositesForFixedPoints valuationRing4.a) {ι : Type} [Fintype ι]
    (𝒢 : ι → EquivariantFiltrationPair valuationRing4.a) (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) (i₀ : ι) :
    ∃ (O₂ : AdmissibleData K (finitaryGL p)) (i : EquivariantEmbedding O₁.a O₂.a) (Φ : EquivariantFamilyData (((𝒢 i₀).transfer3 j).transfer3 i) 0),
      (∀ k, Φ.HasDefectBound (((𝒢 k).transfer3 j).transfer3 i) 0) ∧
      norm2 Φ.shiftedVertexProduct ^ 2 ≤ (((𝒢 i₀).transfer3 j).transfer3 i).S ^ 2 / 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  choose Φ Ψ bounded_images_form_sublattice admissibleMultiplicityFamilies cut using fun n => exists_step_fibers_with_defect_bounds valuationRing4.one 𝒢 h i₀ (ε := ε n) Nat.one_div_pos_of_nat
  have indep := fun n => EquivariantFamilyData.gram_shifted_vertex_products_le valuationRing4.one hc (Φ n) (bounded_images_form_sublattice n) (Ψ n)
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) O₁.scaledGermValuation
  have one : ∀ _ : ℕ, O₁.M.mass2 = 1 := fun _ => O₁.one
  obtain ⟨Φ', ⟨hLimitLeft, hbl⟩, ⟨hLim, hLimitSpec⟩, hK, -⟩ := EquivariantFamilyData.exists_limit_of_cauchy E hε fun n => (Φ n).map valuationRing4.one j
  obtain ⟨limitPoint, ⟨hBddQ, hbq⟩, ⟨hLimQ, hLimitSpec2⟩, -⟩ :=
    EquivariantFamilyData.exists_limit_of_cauchy (E.upper_companion (tau2 p)) hε fun n => (Ψ n).map valuationRing4.one (j.upper_companion (tau2 p))
  refine ⟨T.src, E.i, Φ', fun k => hK _ fun n => (Φ n).map_defect_bound valuationRing4.one j (admissibleMultiplicityFamilies n k), ?_⟩
  simp only [EquivariantFamilyData.map_shiftedVertexProduct, EquivariantFamilyData.map_sig, EquivariantEmbedding.toFiltration_restrict] at hLimitLeft hbl hLim hLimitSpec hBddQ hbq hLimQ hLimitSpec2
  replace hbq : limitPoint.shiftedVertexProduct = E.U.lim fun n => j.toFiltration3 (Ψ n).shiftedVertexProduct := hbq
  replace hLimitSpec2 : limitPoint.sig = E.U.lim fun n => j.toFiltration3 (Ψ n).sig := hLimitSpec2
  obtain ⟨w, hw⟩ : ∃ w, w = T.src.a.toFiltration3 (swapCoords p 0 1) limitPoint.shiftedVertexProduct := ⟨_, rfl⟩
  have hLimit3 : w = E.U.lim fun n => j.toFiltration3 (valuationRing4.a.toFiltration3 (swapCoords p 0 1) (Ψ n).shiftedVertexProduct) := by
    simp only [hw, hbq, E.action_ultralimitFiltration _ hBddQ, j.toFiltration_equivariant]
  have hHyperfilterBound : IsFlatAt (hyperfilter ℕ) (N := fun _ => O₁.M) fun n => j.toFiltration3 (valuationRing4.a.toFiltration3 (swapCoords p 0 1) (Ψ n).shiftedVertexProduct) :=
    hBddQ.of_eventually_measure_eq fun n => by rw [j.toFiltration_equivariant]; exact FiniteRankModel.isoTransfer_preserves_total _ _ _
  have hNormEq : norm2 w = norm2 limitPoint.shiftedVertexProduct := hw ▸ ResidualDecomposition.normFromZero_action _ _ _
  have hGramNonpos : pairing2 Φ'.shiftedVertexProduct w ≤ 0 := by
    have lim := hε.mul (E.U.tendsto_scaled_norm one hBddQ)
    rw [zero_mul] at lim
    rw [hbl, hLimit3]
    refine le_of_tendsto_of_tendsto' (E.U.tendsto_scaled_inner one hLimitLeft hHyperfilterBound) lim fun n => ?_
    simpa only [gram_toFiltration2, normFromZero_toFiltration] using indep n
  have col : norm2 w ^ 2 ≤ pairing2 Φ'.sig w := by
    have lim := (E.U.tendsto_scaled_inner one hLimQ hBddQ).sub hε
    have lim' := E.U.tendsto_scaled_inner one hLim hHyperfilterBound
    rw [sub_zero, ← hLimitSpec2, ← hbq, limitPoint.gram_sig_shifted, ← hNormEq] at lim
    rw [← hLimitSpec, ← hLimit3] at lim'
    refine le_of_tendsto_of_tendsto' lim lim' fun n => ?_
    simpa only [gram_toFiltration2] using cut n
  have sum := norm_sq_add_le_of_obtuse Φ'.gram_sig_shifted.ge col hGramNonpos
  have low := limitPoint.half_S_sq_le_norm_shifted_sq T.src.one
  rw [transfer_S O₁.one, transfer_S valuationRing4.one, dual_S valuationRing4.one] at low
  rw [Φ'.norm_sig_sq T.src.one, hNormEq] at sum
  rw [transfer_S O₁.one, transfer_S valuationRing4.one] at sum ⊢
  linarith
theorem exists_compatible_extension2 (O : AdmissibleData K (finitaryGL p)) {ι : Type} [Fintype ι] (𝒢 : ι → EquivariantFiltrationPair O.a) (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k))
    (i₀ : ι) : ∃ (O' : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a O'.a) (𝒢' : ι → EquivariantFiltrationPair O'.a) (P : EquivariantFiltrationPair O'.a),
      (∀ i, d.AffineCompatible (𝒢 i) (𝒢' i)) ∧ (∀ i, Compatible3 (𝒢' i) P) ∧ IsExtremalWitness (𝒢' i₀) P := by
  obtain ⟨T, ⟨σ⟩⟩ := exists_shift_weighted_dist_le succEmbedding O.scaledGermValuation
  obtain ⟨O₁, valuationRing4, d₁, j, hEmbedding, hc, h₁⟩ := exists_universal_opposites_transfer T.src (fun i => (𝒢 i).transfer3 σ.E.i)
    fun i k => (transfer_compatible_iff _).2 (h i k)
  have h₀ : ∀ i k, Compatible3 (hEmbedding i) (hEmbedding k) := fun i k =>
    (transfer_compatible_iff j).1 ((h₁ i).realizations_compatible (h₁ k) ((transfer_compatible_iff _).2 (h i k))).1
  obtain ⟨O₂, i₂, Φ, hK, hb⟩ := exists_stepFiber_halfBound j hc hEmbedding h₀ i₀
  obtain ⟨companion, c, b', hgr, hb'⟩ := exists_fixed_asymptotic_ext (O₂.upper_companion (reindexHom p succEmbedding)) Φ.b Φ.action_b_eq
  obtain ⟨Q, -, hQBase, hQAux, hdist, hG⟩ := Φ.exists_rounded_family O₂.one hb c hgr hb'
  obtain ⟨targetRing, hTransferSpec, P, hP, hG'⟩ := Q.exists_extension_of_support_point companion hQBase
  choose G₃ hComparison27 hQ using fun k => hG _ (hK k)
  choose comparisonFamily hDegLe3 hcomp using fun k => hG' _ (hQ k)
  have hCompositeMap : ∀ k, (σ.E'.i.pushforward2.trans ((d₁.upper_companion _).trans ((i₂.pushforward2.upper_companion _).trans (c.trans hTransferSpec)))).AffineCompatible
      (𝒢 k) (comparisonFamily k) := fun k =>
    ((affine_compatible_transfer σ.E'.i (𝒢 k)).congr ⟨rfl, rfl⟩ (σ.torsion_eq_iff_mod_eq (𝒢 k))).trans
      (((h₁ k).upper_companion succEmbedding).trans (((affine_compatible_transfer i₂ _).upper_companion succEmbedding).trans ((hComparison27 k).trans (hDegLe3 k))))
  refine ⟨targetRing, _, comparisonFamily, P, hCompositeMap, hcomp, refines_of_close_f0 targetRing.one (hcomp i₀)
    (x := (((hEmbedding i₀).transfer3 j).transfer3 i₂).S ^ 2) ?_ ?_ ?_⟩
  · have h₂ := S_le_of_affine_compatible (O₂.upper_companion (reindexHom p succEmbedding)).one ((hComparison27 i₀).trans (hDegLe3 i₀))
    rw [reindex_S O₂.one] at h₂
    exact pow_le_pow_left₀ dist_nonneg h₂ 2
  · have h₂ := projectiveStarNorm_le_map companion.one hTransferSpec.toDimensionPreservingMap fun s => Q.F (projectiveVector s)
    have h₃ : P.doubleLowerThreshold = projectiveStarNorm (fun s => hTransferSpec.toDimensionPreservingMap.toFiltration3 (Q.F (projectiveVector s))) ^ 2 := by
      simp only [doubleLowerThreshold, vectorStarAtInfinity, projectiveStarNorm, fun s => hP _ (projectiveVector_ne_zero s)]; rfl
    have h₄ : norm2 (P.f 0) = norm2 (Q.F (e p 0)) := by
      rw [f, hP _ (e_ne_zero2 0)]; exact norm_toFiltration _ _
    rw [h₃, h₄]
    exact hQAux.trans (pow_le_pow_left₀ dist_nonneg h₂ 2)
  · rw [← hdist, f, hP _ (e_ne_zero2 0), (hDegLe3 i₀).1, (hComparison27 i₀).1, reindex_f]
    refine pow_le_pow_left₀ dist_nonneg ?_ 2
    have h₂ := (lipschitz_toFiltration hTransferSpec.toDimensionPreservingMap).dist_le_mul (Q.F (e p 0))
      ((((p : ℝ≥0) + 1) / 2) • c.toFiltration3 ((((hEmbedding i₀).transfer3 j).transfer3 i₂).f 1))
    rw [toFiltration_smul] at h₂
    simpa [EquivariantDimensionMap.toFiltration3] using h₂

end AuxiliaryTheory.PrimeCoordinates
