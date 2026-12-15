/- Reading edition
Shows that configurations agreeing on a subspace through all steps yield equal graded jet
spaces and equal approximation maps there, including localized versions on graded pieces
and invariance under index shifts.
-/

module

public import P.PrimeCoordinates.R.RoundedCellApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {A B : M.Sub Unit}

structure CellAgreement (A : M.Sub Unit) (c c' : LocalModels.CellDecomposition M) : Prop where
  eval_pairing_cancels : Filtration2.IsCellSplit c.z c.z' A
  rightCondition : Filtration2.IsCellSplit c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace CellAgreement
variable {c c' : LocalModels.CellDecomposition M} (h : CellAgreement A c c')
include h
theorem symm : CellAgreement A c' c := ⟨h.rightCondition, h.eval_pairing_cancels, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : CellAgreement A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.eval_pairing_cancels.smul _, h.rightCondition.smul _, fun t => ?_, fun t =>
      ?_⟩ <;> simp only [LocalModels.CellDecomposition.smul, Filtration2.smul_step_of_ne_zero hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedFamily M} (hFamily14 : 𝔟 ≤ SaturatedFamily.const A)
include hg hFamily14
private theorem leadingSpace_inf_eq (R j : ℕ) : 𝔟.leadingCoefficientSpace g c.z R j ⊓ A = 𝔟.leadingCoefficientSpace g c'.z R j ⊓ A := by
  have jets : 𝔟.jets g (2 * R + 1) ≤ productSub fun _ => A := (SaturatedFamily.jets_mono hFamily14 g _).trans_eq
      (SaturatedFamily.jet_const A hg _)
  have hInfStepEq : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.jets g (2 * R + 1) ⊓ productSub (fun i => z.step (a i)) =
      𝔟.jets g (2 * R + 1) ⊓ productSub fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← sigmaTensor_inf, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans jets
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.jets g (2 * R + 1) ⊓ X).map (coord2 K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : act2 M.W (coord2 K _ j) x = ∑ i, coord2 K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [arithmeticAction_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_sigmaTensor_iff _ x).1 (jets hx.1) i)
  rw [SaturatedFamily.leadingCoefficientSpace, SaturatedFamily.leadingCoefficientSpace, sup_inf_assoc_of_le _ (lead _),
      sup_inf_assoc_of_le _ (lead _), hInfStepEq c.z, hInfStepEq c'.z]
  simp only [h.z]

private theorem gradedJet_le_of_R_eq (hR : c.R = c'.R) : 𝔟.gradedJetSpace g c ≤ 𝔟.gradedJetSpace g c' := by
  have le : 𝔟.gradedJetSpace g c ≤ A :=
    (SaturatedFamily.gradedJetSpace_mono c hFamily14).trans_eq ((SaturatedFamily.gradedJetSpace_const hg c A).trans
        (c.cellClosure_of_isCellSplit h.eval_pairing_cancels))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.leadingSpace_inf_eq hg hFamily14, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem gradedJet_eq : 𝔟.gradedJetSpace g c = 𝔟.gradedJetSpace g c' := by
  let wide : LocalModels.CellDecomposition M → ℕ → LocalModels.CellDecomposition M := fun c n => ⟨c.z, c.z',
      c.R + n, c.of_equiv2, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.gradedJetSpace g (wide c n) = 𝔟.gradedJetSpace g c := fun c n =>
    SaturatedFamily.gradedJetSpace_translate hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : CellAgreement A (wide c c'.R) (wide c' c.R) := ⟨h.eval_pairing_cancels, h.rightCondition, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.gradedJet_le_of_R_eq hg hFamily14 (add_comm _ _)) (H.symm.gradedJet_le_of_R_eq hg hFamily14 (add_comm _ _))
end CellAgreement

private theorem det_chartMatrix_ne_zero (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero

variable [Infinite K] {Λ : FrobeniusData K} (j : ℕ) (s : OnePoint K)

private theorem exists_gen_approx2 (x : ApproximableFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ValuedLattice.dist2 x (ApproximableFamily.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, controlled_approx_of_same_point⟩ := x.2 ε hε
  have up : ∀ k, ∃ otherFamily2 h', ApproximableFamily.gen Λ (k + f) otherFamily2 h' = ApproximableFamily.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨otherFamily2, h', e⟩ := ih
      exact ⟨otherFamily2.pull Λ, _, by rw [add_right_comm, ApproximableFamily.gen_succ_pull _ h', e]⟩
  obtain ⟨otherFamily2, h', e⟩ := up j
  exact ⟨f, otherFamily2, h', e ▸ (ApproximableFamily.dist_le_iff_forall _ _ ε).2 controlled_approx_of_same_point⟩

private theorem constantLift_eq_gen (A : M.Sub Unit) (f : ℕ) : ApproximableFamily.constantLift Λ A =
    ApproximableFamily.gen Λ f (.const A) (SaturatedFamily.const_finiteDegree_and_degree_zero A).1 :=
  ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 A _).symm

private theorem approxMap_constLift {c : LocalModels.CellDecomposition M} (h : Filtration2.IsCellSplit c.z c.z' A) :
    ApproximableFamily.gradedJetMap j s c (ApproximableFamily.constantLift Λ A) = A := by
  rw [constantLift_eq_gen A (j + 0), ApproximableFamily.gradedJetMap_gen, SaturatedFamily.gradedJetSpace_const
      (det_chartMatrix_ne_zero _)]
  exact (c.smul (Λ.q ^ 0)).cellClosure_of_isCellSplit (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem CellAgreement.gradedJetMap {c c' : LocalModels.CellDecomposition M} (h : CellAgreement A c c') {y :
    ApproximableFamily Λ M} (hy : y ≤ ApproximableFamily.constantLift Λ A) :
    ApproximableFamily.gradedJetMap j s c y = ApproximableFamily.gradedJetMap j s c' y := by
  refine ValuedLattice.eq_of_valDist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨i, 𝔟, fin, controlled_approx_of_same_point⟩ := exists_gen_approx2 j y (half_pos hε)
  have hGenDistLeHalf : ValuedLattice.dist2 y (ApproximableFamily.gen Λ (j + i) _ (fin.inf2
      (SaturatedFamily.const_finiteDegree_and_degree_zero A).1)) ≤ ε / 2 := by
    rw [ApproximableFamily.gen_inf _ fin (SaturatedFamily.const_finiteDegree_and_degree_zero A).1,
        ← constantLift_eq_gen, ← inf_eq_left.2 hy]
    exact (ValuedLattice.valDist_inf_le _ _ _).trans controlled_approx_of_same_point
  have hUniformDistBound : ∀ c : LocalModels.CellDecomposition M, ValuedLattice.dist2 (ApproximableFamily.gradedJetMap j s c y)
      (ApproximableFamily.gradedJetMap j s c (ApproximableFamily.gen Λ (j + i) _ (fin.inf2
          (SaturatedFamily.const_finiteDegree_and_degree_zero A).1))) ≤ ε / 2 := fun c =>
    (ValuedLattice.valDist_map_le (ApproximableFamily.gradedJetMap j s c).monotone
        (ApproximableFamily.val_gradedJetMap j s c) _ _).trans hGenDistLeHalf
  have h₁ := hUniformDistBound c
  have h₂ := hUniformDistBound c'
  rw [ApproximableFamily.gradedJetMap_gen] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).gradedJet_eq (det_chartMatrix_ne_zero _) fun _ => inf_le_right] at h₁
  rw [ValuedLattice.valDist_comm] at h₂
  linarith [ValuedLattice.valDist_triangle (ApproximableFamily.gradedJetMap j s c y) _
      (ApproximableFamily.gradedJetMap j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem approxMap_inf_split {c : LocalModels.CellDecomposition M} (hAB : A ⊓ B = ⊥) (hA :
    Filtration2.IsCellSplit c.z c.z' A) (hB : Filtration2.IsCellSplit c.z c.z' B)
    {x : ApproximableFamily Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    ApproximableFamily.gradedJetMap j s c x ⊓ A = ApproximableFamily.gradedJetMap j s c (x ⊓ ApproximableFamily.constantLift Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← ValuedLattice.val_sup_add_val_inf2, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), CompleteValuedLattice.val_bot, add_zero]
  have sum : val x = val (x ⊓ ApproximableFamily.constantLift Λ A) + val (x ⊓ ApproximableFamily.constantLift Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((ApproximableFamily.tendsto_val_inf_apply x (ApproximableFamily.constantLift Λ A)).add
          (ApproximableFamily.tendsto_val_inf_apply x (ApproximableFamily.constantLift Λ B))).congr fun t => ?_)
    rw [← ApproximableFamily.val_apply2 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, Filtration2.IsCellSplit c.z c.z' A → ApproximableFamily.gradedJetMap j s c (x ⊓
      ApproximableFamily.constantLift Λ A) ≤ A := fun hA =>
    ((ApproximableFamily.gradedJetMap j s c).monotone inf_le_right).trans_eq (approxMap_constLift j s hA)
  have split : ApproximableFamily.gradedJetMap j s c (x ⊓ ApproximableFamily.constantLift Λ A) ⊔
      ApproximableFamily.gradedJetMap j s c (x ⊓ ApproximableFamily.constantLift Λ B) =
      ApproximableFamily.gradedJetMap j s c x :=
    ValuedLattice.eq_of_le_of_val_le
      (sup_le ((ApproximableFamily.gradedJetMap j s c).monotone inf_le_left)
          ((ApproximableFamily.gradedJetMap j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), ApproximableFamily.val_gradedJetMap, ApproximableFamily.val_gradedJetMap,
          ApproximableFamily.val_gradedJetMap, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem gradedJet_step_inf_graded {e c c' : LocalModels.CellDecomposition M} (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t,
    Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t))
    (hc : Filtration2.CancelsOnSteps e.z e.z' c.z ∧ Filtration2.CancelsOnSteps e.z e.z' c.z') (hc' :
        Filtration2.CancelsOnSteps e.z e.z' c'.z ∧ Filtration2.CancelsOnSteps e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ gradedPiece e m = c'.z.step t ⊓ gradedPiece e m ∧
      c.z'.step t ⊓ gradedPiece e m = c'.z'.step t ⊓ gradedPiece e m) (t : ℝ) :
    (ξ.gradedJetSpace j s c).step t ⊓ gradedPiece e m = (ξ.gradedJetSpace j s c').step t ⊓ gradedPiece e m := by
  have k := c.of_equiv2.compatible_pairs_swap e.of_equiv2 hc.1 hc.2
  have k' := c'.of_equiv2.compatible_pairs_swap e.of_equiv2 hc'.1 hc'.2
  have H : CellAgreement (gradedPiece e m) c c' :=
    ⟨piece_isCellSplit_of_cancels c.of_equiv2 k.1 k.2 m, piece_isCellSplit_of_cancels c'.of_equiv2 k'.1 k'.2 m,
        fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ gradedPiece e m) ⊔ ((ξ.step t).1 u ⊓ combined_hypotheses e m) := fun u =>
    eq_piece_sup_complement (hξ u t) m
  exact (approxMap_inf_split j s (piece_inf_complement_eq_bot e m) H.eval_pairing_cancels
      (complement_isCellSplit_of_cancels c.of_equiv2 k.1 k.2 m) split).trans
    ((H.gradedJetMap j s inf_le_right).trans
      (approxMap_inf_split j s (piece_inf_complement_eq_bot e m) H.rightCondition
          (complement_isCellSplit_of_cancels c'.of_equiv2 k'.1 k'.2 m) split).symm)

theorem gradedJet_eq_of_shift {e c c' : LocalModels.CellDecomposition M} {cs : ℤ → LocalModels.CellDecomposition M}
    {k : ℤ → ℤ} (hc : GluedAlongPieces e c cs)
    (hc' : GluedAlongPieces e c' fun m => shiftCell (cs m) (k m)) (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t,
        Filtration2.CancelsOnSteps e.z e.z' (ξ.eval2 t))
    (hk : ∀ m, Filtration2.CancelsOnSteps e.z e.z' (cs m).z ∧ Filtration2.CancelsOnSteps e.z e.z' (cs m).z') :
        ξ.gradedJetSpace j s c' = ξ.gradedJetSpace j s c := by
  refine Filtration2.ext (funext fun t => eq_of_pieces_eq (ξ.gradedJetSpace_cancels_of_eval j s c' e.of_equiv2
      hξ hc'.eval_pairing_cancels.1 hc'.eval_pairing_cancels.2 t)
    (ξ.gradedJetSpace_cancels_of_eval j s c e.of_equiv2 hξ hc.eval_pairing_cancels.1 hc.eval_pairing_cancels.2 t) fun m _ => ?_)
  rw [gradedJet_step_inf_graded j s ξ hξ hc'.eval_pairing_cancels (shiftCell_cancels (hk m) _) (hc'.eq m),
    gradedJet_step_inf_graded j s ξ hξ hc.eval_pairing_cancels (hk m) (hc.eq m), ξ.gradedJetSpace_translate j s (cs m) _ (k m) rfl rfl]

end AuxiliaryTheory.PrimeCoordinates
