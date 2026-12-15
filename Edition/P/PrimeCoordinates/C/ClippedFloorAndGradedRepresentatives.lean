/- Reading edition
Represents truncated filtrations by clipped integer floors and bounds the distance between
jet steps when grading representatives agree outside a measurable exceptional set.
-/

module

public import P.PrimeCoordinates.R.RoundedCellApproximation
public import P.Filtrations.F.FlatOppositeFamilyRepresentation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
open Set Filtration2.Flat

def clippedFloor2 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_clipped_floor_iff {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ clippedFloor2 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clippedFloor2, Int.le_floor, le_max_iff, le_min_iff]

theorem clipped_floor_mem_Icc (R : ℕ) (x : ℝ) : clippedFloor2 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_clipped_floor_iff.2 (.inl (by simp)), ?_⟩
  rw [clippedFloor2, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem clipped_floor_eq_floor {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clippedFloor2 R x = ⌊x⌋ := by
  rw [clippedFloor2, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_clipped_floor (R : ℕ) : Measurable fun x => (clippedFloor2 R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Filtration2.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem memLp_clipped_floor (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (clippedFloor2 R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((measurable_clipped_floor R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (clipped_floor_mem_Icc R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem rep_normalize_trunc {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => clippedFloor2 R (f ω)) (normalizeTrunc R x) := by
  refine rep_of_superlevel_steps ((measurable_clipped_floor R).comp (Φ.measurable_coe_real hx))
      (memLp_clipped_floor (Φ.measurable_coe_real hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (clippedFloor2 R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, le_clipped_floor_iff]
  rw [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.consistentBlockSum_univ.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (consistentBlockSum_superlevel hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.consistentBlockSum_empty.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure GradingRep (Φ : Filtration2.Flat (M.Sub Unit) ν) (c : LocalModels.CellDecomposition M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.consistentBlockSum {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.consistentBlockSum {ω | t ≤ -μ ω} (c.z'.step t)

theorem IsRoundedCell.grading_rep {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : LocalModels.CellDecomposition M}
    (h : IsRoundedCell n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : GradingRep Φ c fun ω => clippedFloor2 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => clippedFloor2 R (κ * f ω + θ)) c.z := h.z ▸ rep_normalize_trunc (translate2 (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.measurable_coe_real hz).neg (Φ.memLp hz).neg
  exact ⟨consistentBlockSum_superlevel hz, h.zPrime_eq_of_isOpposite (Filtration2.Flat.of_equiv2 hz hy)
      (Filtration2.Flat.eval_pairing_cancels hn hn' hy) ▸ consistentBlockSum_superlevel hy⟩

variable {e c c' : LocalModels.CellDecomposition M} {μ φ ψ : Ω → ℤ}
theorem GradingRep.gradedPiece (h : GradingRep Φ e μ) (m : ℤ) : Φ.consistentBlockSum {ω | μ ω = m} (gradedPiece e m) :=
  ((h.z m).inf2 (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem GradingRep.shift (h : GradingRep Φ c φ) (k : ℤ) : GradingRep Φ (shiftCell c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem GluedAlongPieces.grading_rep {cs : ℤ → LocalModels.CellDecomposition M} (h : GluedAlongPieces e c cs)
    (he : GradingRep Φ e μ) (hμ : ∀ ω, μ ω ∈ pieceRange e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, GradingRep Φ (cs m) (φ m)) : GradingRep Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, Filtration2.IsCellSplit e.z e.z' S →
      (∀ m, S ⊓ gradedPiece e m = T m ⊓ gradedPiece e m) → (∀ m, Φ.consistentBlockSum (E m) (T m)) →
          Φ.consistentBlockSum {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [eq_sup_inf_pieces hS]
      simp only [eq]
      refine (consistentBlockSum.finset_sup2 _ fun m _ => (hE m).inf2 (he.gradedPiece m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.eval_pairing_cancels.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.eval_pairing_cancels.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem GradingRep.dist_jet_step_le_of_agree_off [Infinite K] {Λ : FrobeniusData K} (h : GradingRep Φ c φ) (h' :
    GradingRep Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : ProjectiveFiltration Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    ValuedLattice.dist2 ((ξ.gradedJetSpace j s c).step a) ((ξ.gradedJetSpace j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_consistentBlockSum hB
  obtain ⟨T, hT⟩ := Φ.exists_consistentBlockSum hB.compl
  have split : ∀ {E U}, Φ.consistentBlockSum E U → IsSplitAlong T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.val_eq_measure]
  refine ξ.gradedJetSpace_dist_le_four_dim j s c c' (hS.isCompl_step_of_no_atom hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).inf2 hT).unique2 (((h'.z a).inf2 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).inf2 hT).unique2 (((h'.z' a).inf2 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end AuxiliaryTheory.PrimeCoordinates
