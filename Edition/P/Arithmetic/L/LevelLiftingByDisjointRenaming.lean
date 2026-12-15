/- Reading edition
Combines independence and displacement estimates with a centered norm identity to select a
renaming whose box sum satisfies the next level bounds.
-/

import P.Arithmetic.I.IndependentRenamingReductionStatements
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers

theorem centered_box_centered3 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

theorem dependsOn_finset_mono {Γ : Type} {E : SampleDomain → Γ} {J J' : Finset CoordSlot} (h : DependsOn E (J : Set CoordSlot)) (hIndexJ : J ⊆ J') :
    DependsOn E (J' : Set CoordSlot) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hIndexJ (Finset.mem_coe.1 hi)))

theorem embedInterval {ι : Type} (W : Finset ι) (q : ι → Finset CoordSlot → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CoordSlot, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hIndexJ⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hIndexJ
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem le_sqrt_two_mul_add_of_sq_eq2 {X r D δ : ℝ} (hXNonneg15 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hTwoRLe : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hTwoRLe 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hXNonneg15 hB two_ne_zero).1 hsq

theorem norm_centered_box_smul_sq {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    norm2 (y ⊞₂ g • y).center2 ^ 2 = 4 * norm2 y.center2 ^ 2 - dist y (g • y) ^ 2 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hnm : norm2 (g • y).center2 = norm2 y.center2 := MidpointSplitting.norm_truncation_modular_action g y
  have hSmulInvariant : (g • y).mean2 = y.mean2 := EquivariantModel.degree_actOn A.toEquivariantModel g y
  have e1 := MetricCone.normOf_box_sq y.center2 (g • y).center2
  have e2 := MetricCone.dist_sq_eq_norm_sq_sub_inner y.center2 (g • y).center2
  have hDistSqCentered : dist y (g • y) ^ 2 = dist y.center2 (g • y).center2 ^ 2 := by
    rw [Filtration2.dist_sq_eq_truncation_add_degree hm y (g • y), hSmulInvariant]; ring
  rw [← centered_box_centered3]
  rw [hnm] at e1 e2
  linarith

theorem level_step_of_indep_and_displacement (hR : DegreeTransferLaws) (hX : IndepRename) (hD : IndepDisplacement) (hF : DisjointMove) : LevelStepLifting2 := by
  classical
  have hT : HeightTransfer2 := hR.2.2.2.1
  have hRLast : DegreeRenamingInvariance := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m hSetAux hTranslate he hExtra
  obtain ⟨truncatedSupport, hIntAux, hD3⟩ := id hSetAux
  have hSmul : ∀ g : finiteRenamingGroup, S.ActiveKeysBounded (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hRLast d y S.depth5 g truncatedSupport hIntAux
    exact (show A.isFiniteBasic (g • y) ∧ LocalModels.IsIntegerStep (g • y) S.depth5 ∧ d.D (g • y) ≤ S.Db from ⟨a, b, c.le.trans hD3⟩)
  have hSqrtNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  have hReduceEquivariant : ∀ (P : Nat.Primes) (k : finiteRenamingGroup), A.restrictValue P (k • y) = k • A.restrictValue P y := fun P k => A.reduce_action P k y
  obtain ⟨badSet, hB1, h1⟩ := hTranslate
  obtain ⟨N₀, hN₀⟩ := embedInterval S.W (fun P J => P ∉ badSet → ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set CoordSlot) ∧ Indep E (PrimeCoordinates.restrictTo I) ∧ (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧
      dist (A.restrictValue P y) w ≤ e)
    (fun P J J' hIndexJ hq hP => by
      obtain ⟨Γ, E, w, hE, hCommute13⟩ := hq hP
      exact ⟨Γ, E, w, dependsOn_finset_mono hE hIndexJ, hCommute13⟩)
    (fun P hP => by
      by_cases hNotMem31 : P ∈ badSet
      · exact ⟨∅, fun h => absurd hNotMem31 h⟩
      · obtain ⟨Γ, E, w, hRecurrence5, hfix, hdist⟩ := h1 P hP hNotMem31
        obtain ⟨J, hIndexJ⟩ := hRecurrence5.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hIndexJ, hRecurrence5, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ badSet → ∃ (Γ : Type) (E : SampleDomain → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset CoordSlot) : Set CoordSlot) ∧ Indep E (PrimeCoordinates.restrictTo I) ∧
      (∀ h : finiteRenamingGroup, rename2 h E = E → h • w = w) ∧ dist (A.restrictValue P y) w ≤ e := fun P hP hNotMem31 => by
    obtain ⟨Γ, E, w, hE, hCommute13⟩ := hN₀ P hP hNotMem31
    exact ⟨Γ, E, w, dependsOn_finset_mono hE Finset.subset_union_right, hCommute13⟩
  obtain ⟨g, K', hK', hRenaming⟩ := PrimeCoordinates.exists_involutive_swap_disjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hIDisjointUnion : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hDisjoint : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hUnionSub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have hGI : IsRenamingAwayFrom I g := by
    unfold IsRenamingAwayFrom; exact ⟨(I ∪ N₀) \ I ∪ K', hIDisjointUnion, (PrimeCoordinates.isInvolutiveSwap.renaming hRenaming).1⟩
  obtain ⟨g', N', hNN', hNPrime, hIndepAux⟩ := hF y truncatedSupport (I ∪ N₀)
  obtain ⟨exceptSet, hExceptCard2, h3⟩ := hT S y (g' • y) hSetAux (hSmul g')
  obtain ⟨P, hPMem, hNotMem31⟩ : ∃ P ∈ S.W, P ∉ badSet ∪ exceptSet := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ badSet ∪ exceptSet from fun P hP => hno P hP)
    have hCardUnion := Finset.card_union_le badSet exceptSet
    have hc : (S.W.card : ℝ) ≤ badSet.card + exceptSet.card := by exact_mod_cast hc1.trans hCardUnion
    have h0 : (0 : ℝ) ≤ exceptSet.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at hNotMem31
  obtain ⟨Γ, E, w, hGammaSpec13, hRecurrence5, hfix, hdist⟩ := hN P hPMem hNotMem31.1
  obtain ⟨-, -, hDistBound, -⟩ := h3 P hPMem hNotMem31.2
  rw [hReduceEquivariant P g'] at hDistBound
  have hApply12 := hX E I ((I ∪ N₀) \ I) K' g hIDisjointUnion hDisjoint (dependsOn_finset_mono hGammaSpec13 hUnionSub) hRenaming hRecurrence5
  have hIndep : Indep (rename2 g' E) E := PrimeCoordinates.indep_of_disjoint_supports (hIndepAux E hGammaSpec13) hGammaSpec13 hNN'.symm
  have heq := hD E w g g' hfix hApply12.1 hIndep
  have hlip : dist (A.restrictValue P y) (A.restrictValue P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.lipschitz_reduce P).dist_le_mul y (g • y)
  rw [hReduceEquivariant P g] at hlip
  have a1 := dist_triangle4 w (A.restrictValue P y) (g • A.restrictValue P y) (g • w)
  have a2 := dist_triangle4 (A.restrictValue P y) w (g' • w) (g' • A.restrictValue P y)
  have b1 := _root_.dist_smul g (A.restrictValue P y) w
  have hDistSmul := _root_.dist_smul g' w (A.restrictValue P y)
  have hDistComm := dist_comm w (A.restrictValue P y)
  have hd' : Real.sqrt 2 * norm2 y.center2 ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * norm2 y.center2 := mul_nonneg (Real.sqrt_nonneg _) (MetricCone.normOf_nonneg _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hNPrime, mul_pow, hs]
  have hchain : Real.sqrt 2 * norm2 y.center2 - (4 * e + S.translateWitt) ≤ dist y (g • y) := by linarith
  have hnorm : norm2 (y ⊞₂ g • y).center2 ≤ Real.sqrt 2 * norm2 y.center2 + (4 * e + S.translateWitt) :=
    le_sqrt_two_mul_add_of_sq_eq2 (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) (by linarith) dist_nonneg (norm_centered_box_smul_sq g y) hchain
  obtain ⟨exceptSet2, hExceptCard, h2⟩ := hT S y (g • y) hSetAux (hSmul g)
  refine ⟨g, hGI, hnorm, ?_⟩
  unfold HasIndependentInvariantApprox FrobeniusData.ForMostGoodPrimes
  refine ⟨badSet ∪ exceptSet2, ?_, fun Q hQ hQNotMem => ?_⟩
  · have hc := Finset.card_union_le badSet exceptSet2
    have hc' : ((badSet ∪ exceptSet2).card : ℝ) ≤ badSet.card + exceptSet2.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQNotMem
    obtain ⟨Γ, E, w, hGammaSpec13, hRecurrence5, hfix, hdist⟩ := hN Q hQ hQNotMem.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQNotMem.2
    rw [hReduceEquivariant Q g] at h2b
    have hApply12 := hX E I ((I ∪ N₀) \ I) K' g hIDisjointUnion hDisjoint (dependsOn_finset_mono hGammaSpec13 hUnionSub) hRenaming hRecurrence5
    refine ⟨Γ × Γ, PrimeCoordinates.pair2 (rename2 g E) E, w ⊞₂ g • w, hApply12.2, fun h hh => ?_, ?_⟩
    · have hA : rename2 h (rename2 g E) = rename2 g E := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).1) hh
      have hB : rename2 h E = E := congrArg (fun F : SampleDomain → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hFixSmul : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show rename2 g⁻¹ (rename2 h (rename2 g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := EquivariantModel.actOn_add (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hFixSmul]
    · have hAddDistBound := MetricCone.dist_box_eq_of_compatible (A.restrictValue Q y) (g • A.restrictValue Q y) w (g • w)
      have b1 := _root_.dist_smul g (A.restrictValue Q y) w
      have hDistTriangle := dist_triangle (A.restrictValue Q (y ⊞₂ g • y)) (A.restrictValue Q y ⊞₂ g • A.restrictValue Q y) (w ⊞₂ g • w)
      linarith

theorem level_step_lifting_reduction : LevelStepLiftingReduction := fun _ _ hR hX hD hF => level_step_of_indep_and_displacement hR hX hD hF

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.LevelStepLifting
