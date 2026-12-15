/- Reading edition
Combines discriminant and basis weight bounds with local logarithmic estimates and chart
tree hypotheses to obtain controlled lattice pairs for sufficiently small relative datum
size.
-/

module
public import P.Arithmetic.R.ReducedBasisExponentialBound
public import P.Arithmetic.R.ReducedBasisScaleLowerBound
public import P.Arithmetic.R.ReducedBasesForBoundedDatumFamilies
public import P.Arithmetic.W.WeightedSetupAndLatticeReduction
import P.Arithmetic.C.ConductorBoundsForSmallPrimeEnlargement

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

private theorem IsReducedBasis.mono_of_le {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : IsReducedBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    IsReducedBasis E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, hQ3, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, hQ3.trans hQ, hc⟩
      norm_le := h.norm_le
      abs_le_inv_diag_add := fun v c a => (h.abs_le_inv_diag_add v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem ReducedBasisFamily.controlled_lattice_pair_of_bounds (V : ReducedBasisFamily hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.transferCost * ((discr (V.X o).F).natAbs : ℝ) ^ V.transferCost ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le,
        a⟩) : (V.X o).hasControlledLatticePair B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.selectedLineFrames hT).norm s.nodeErrorBound k v t := fun _ _ _ => FrameSystem.norm_nonneg2 _
  have h4 := (V.reduced o (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)).mono_of_le hQ (hN _)
  have hAuxBound := (V.reduced o (PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le)).mono_of_le hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, hAuxBound, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := ChartFrameData.local_lattice_eq_unit_sublattice C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ FrameSystem.mem_unit_sublattice_iff.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact FrameSystem.exists_smul_mem_unit_sublattice h4.span_eq h4.mem ht
  · exact FrameSystem.prod_mem_unit_sublattice ht (prod_mem_regularFunctions fun i => FrameSystem.mem_of_mem_unit_sublattice (ht i))
  · calc _ ≤ ∏ i, (C.selectedLineFrames hT).norm s.nodeErrorBound 4 v (t i) := FrameSystem.norm_prod_le2 t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem BoundedDatumFamily.exists_uniform_lattice_pair_threshold (hPAux2 : LocalLogSumBound) (hT :
    ChartTreeHypotheses) (hs : s.Admissible5)
    (V : BoundedDatumFamily s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).hasControlledLatticePair (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.exists_reduced_basis_family hT
  obtain ⟨ρ₁, hRho6, h₁⟩ := W.weight_four_lam_le_exp hPAux2 hs hδ
  obtain ⟨ρ₂, hRhoSecond, h₂⟩ := W.exists_small_size_imp_scale_lower_bound hPAux2 hs hδ
  set L : ℝ := (W.transferCost : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set deltaAux := δ / (L + Real.log (L + 1) + 1)
  have hDeltaPos8 : 0 < deltaAux := div_pos hδ (by positivity)
  have hDeltaBound20 : deltaAux * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ deltaAux), lt_min hRho6 (lt_min hRhoSecond hDeltaPos8), fun o ho => ?_⟩
  have hIndexJ := W.one_le_bound3 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).one_le_size
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := one_add_log_discr_le_conductor_size _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have hLogNonneg5 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ deltaAux * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.controlled_lattice_pair_of_bounds o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.transferCost
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (deltaAux * W.J o) :=
          le_mul_of_one_le_right hlog (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (deltaAux * W.J o) :=
          mul_le_mul_of_nonneg_left hLogNonneg5 hL
        nlinarith

theorem controlled_lattice_pairs_of_inputs (hPAux2 : LocalLogSumBound) (hT : ChartTreeHypotheses) : UniformSmallSizeEstimate := by
  intro g d hg δ hδ
  refine ⟨gridCoefficientBound g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : Datum3 g d, X.hasNoSmallResidueChars (gridCoefficientBound g) ∧ ∃ (J : ℝ) (e : Fin (gridDimension g d) → X.K),
      X.IsIntegralSpanningBasis J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.hasControlledLatticePair (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).one_le_size.trans (hs n)))
  have hIndexJ : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := controlled_lattice_pair_of_families hg
    (fun _ _ hs' _ V => BoundedDatumFamily.exists_uniform_lattice_pair_threshold hPAux2 hT hs' V hδ) X J e hX hIndexJ he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end ArithmeticCore.FrobeniusProjectiveFiltration
