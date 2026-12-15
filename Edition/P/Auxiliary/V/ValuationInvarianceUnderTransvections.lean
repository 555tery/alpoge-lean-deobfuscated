/- Reading edition
Transfers independence from split index families to updated families. Then shows
valuations at finite and infinite places are preserved by the corresponding elementary
transvections under pair hypotheses and interlacing weights.
-/

module

public import P.Auxiliary.H.HeightLowerBoundsAndValuationInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.PairSplit

open HeightModel

variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem independent_update_of_split (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {L Y : IntegerProcess} (hL : ∀ i,
    Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.UniformResiduesBelowDepth (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit =>
        Y) fun δ : CombinedHypotheses α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.budget (z δ)))) :
    R.UniformResiduesBelowDepth (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.budget (z δ)) γ q) α p) := by
  rw [← sum_elim_split_eq_update hNonzero, ← sum_elim_split_eq_update hNonzero]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hDataZ.1 δ]

theorem valuation_fin_transvect (hn : 0 < R.n) (h : (Place2.fin u).withinBounds R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CombinedHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + constantLift u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, hAtomCount2, -, hUpdateBound⟩ := hP.budget_relations
  have hL := hP.box_law_add_smul_right ()
  have weightedColumnBlocks := (StructuralData.of_joint_box_law hDataZ).shearMatrix hNonzero (β := 1) (χ :=
      constantLift u) (GrowthScale.exponential_bound_const 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at weightedColumnBlocks
  refine valuation_update_eq W hn h hP.depth hDataZ hNonzero (hP.eventually_eq_add_log.mono fun _ h =>
      h.ge) hAtomCount2 hdt hw hL hUpdateBound (hDataZ.coordinate2 γ) rfl
    (by rw [Function.update_eq_self]; rfl) weightedColumnBlocks.2 ?_ rfl
  have un := independent_update_of_split hDataZ hNonzero (hL.1 ()) (hDataZ.1 γ) hP.mod_equidist_add_smul_right
  rwa [Function.update_eq_self] at un

theorem valuation_inf_transvect (hn : 0 < R.n) (h : (Place2.inf u).withinBounds R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : R.AdmissiblePathPair (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : CombinedHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (constantLift u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, hAtomCount2, hUpdateBound, -⟩ := hP.budget_relations
  have hL := hP.box_law_smul_left_add ()
  have weightedColumnBlocks : StructuralData R (Function.update (Function.update Z γ (Z α)) α (constantLift u • Z α + Z γ)) := by
    have hSwapEstimate := ((StructuralData.of_joint_box_law hDataZ).comp (Equiv.swap α γ).toEmbedding).shearMatrix
        hNonzero (β := 1) (χ := constantLift u)
      (GrowthScale.exponential_bound_const 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert hSwapEstimate using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNonzero.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine valuation_update_eq W hn h hP.depth hDataZ hNonzero (hP.eventually_eq_add_log.mono fun _ h =>
      h.ge) hAtomCount2 hdt hw hL hUpdateBound (hDataZ.coordinate2 α) hAtomCount2
    rfl weightedColumnBlocks.2 (independent_update_of_split hDataZ hNonzero (hL.1 ()) (hDataZ.1 α) hP.mod_equidist_smul_left_add) ?_
  have shearMatrix := W.combination_update_elementary _ γ α (-constantLift u) 1 w hNonzero.symm weightedColumnBlocks.1
      weightedColumnBlocks.2 h.2.1.neg2 (GrowthScale.exponential_bound_const 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNonzero.symm] using hDataZ.coordinate2 γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) shearMatrix
  rw [Function.update_comm hNonzero, Function.update_idem]
  simp [hNonzero.symm, Place2.tripleForm]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.PairSplit
