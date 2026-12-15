/- Reading edition
Establishes dense regular rounding levels, transfers extremal witnesses and represented
weights, and constructs a common extension of a countable chain of weighted systems.
-/

module

public import P.PrimeCoordinates.R.RegularRoundingStepFibers

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair

theorem equivariant_embedding_ext {G : Type} [Group G] {M N : FiniteRankModel.{0} K} {a : GroupAction2 G M} {b :
    GroupAction2 G N} {i j : EquivariantEmbedding a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := SubmoduleModel.Hom.ext h
  rfl

theorem exists_dense_regular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsRegularRoundingLevel p m (l n) := by
  have dense : Dense {l : ℝ≥0 | IsRegularRoundingLevel p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((countable_irregular_rounding_levels (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem extremal_witness_of_weight_witness {σ : AffineWeightedSystem K p} {Y P γ δ} (hY : σ.Has2 Y γ) (hP :
    σ.Has2 P δ) (hc : Compatible3 Y P) (hu : P.IsExtremal)
    (h : IsExtremalWitness (σ.B.weight3 γ) (σ.B.weight3 δ)) : IsExtremalWitness Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (normOf_nonneg _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = importedHeightGapProof Y P ^ 2
  rw [σ.sq_eq_rounding_error_integral hY, ← σ.B.S_sq_eq_rounding_error_integral σ.S.tgt.one, h.eq,
      scaled_coordinate_dist_sq h.compat, scaled_coordinate_dist_sq hc,
      (hY.exists_nonzero_common_multiplier.realizations_compatible hP.exists_nonzero_common_multiplier hc).2,
    hY.exists_nonzero_common_multiplier.1, hP.exists_nonzero_common_multiplier.1, EquivariantDimensionMap.toFiltration3,
        EquivariantDimensionMap.toFiltration3, norm_toFiltration, norm_toFiltration]

structure Over (σ τ : AffineWeightedSystem K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.transfer3 E.i
  weight3 : ∀ γ, τ.B.weight3 γ = (σ.B.weight3 γ).transfer3 E.i'
theorem over_push (σ : AffineWeightedSystem K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_realize σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.has_transfer {σ τ : AffineWeightedSystem K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.Has2 Y γ) :
    τ.Has2 (Y.transfer3 E.i) γ :=
  ⟨h.X ▸ (transfer_compatible_iff E.i).2 hY.compat, h.weight3 γ ▸ E.of_affine_compatible hY.exists_nonzero_common_multiplier⟩

theorem exists_common_chain_extension (s : ℕ → AffineWeightedSystem K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : AffineWeightedSystem K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : EquivariantFiltrationPair (s n).S.src.a), (Y.transfer3 (E n).i).transfer3 (L (n + 1)).i = Y.transfer3 (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_colimit_ext (fun n => (s n).S) E
  have src : ∀ n (Y : EquivariantFiltrationPair (s n).S.src.a), (Y.transfer3 (E n).i).transfer3 (L (n + 1)).i =
      Y.transfer3 (L n).i := fun n Y =>
    congrArg Y.transfer3 (equivariant_embedding_ext (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : EquivariantFiltrationPair (s n).S.tgt.a), (Y.transfer3 (E n).i').transfer3 (L (n + 1)).i' =
      Y.transfer3 (L n).i' := fun n Y =>
    congrArg Y.transfer3 (equivariant_embedding_ext (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact over_push _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.weight3, (h n).weight3, tgt]⟩

end AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
