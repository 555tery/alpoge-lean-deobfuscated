/- Reading edition
Shows that relabelings cancelling on index sets are closed under composition and
inversion, preserve independence, move points by at most twice their centered norm, and
combines these to verify the good primes statement.
-/

import P.PrimeCoordinates.R.RenamingSupportsAndConjugation
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.NumberFields.R.RelativeNearInvarianceAmplification

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
open AuxiliaryTheory.PrimeCoordinates (pair2 restrictTo)

theorem pair_index_mutual_dependence {Γ : Type} {E : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn E (I : Set CoordSlot)) : PrimeCoordinates.determinedBy E (restrictTo I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem CancelsOnSteps.rename_eq_of_disjoint {Γ : Type} {E : SampleDomain → Γ} {I : Finset CoordSlot} {g : finiteRenamingGroup} (k : CancelsOnSteps I g) (h : DependsOn E (I : Set CoordSlot)) :
    rename2 g E = E := funext fun ω => pair_index_mutual_dependence h _ _ (congrFun k ω)

theorem CancelsOnSteps.mono {I I' : Finset CoordSlot} {g : finiteRenamingGroup} (k : CancelsOnSteps I g) (h : I' ⊆ I) : CancelsOnSteps I' g :=
  k.rename_eq_of_disjoint ((PrimeCoordinates.Locality.restrict_dependsOn I').mono (Finset.coe_subset.2 h))

theorem CancelsOnSteps.mul {I : Finset CoordSlot} {g h : finiteRenamingGroup} (k : CancelsOnSteps I g) (k' : CancelsOnSteps I h) : CancelsOnSteps I (g * h) :=
  (congrArg (rename2 g) k').trans k

theorem CancelsOnSteps.inv2 {I : Finset CoordSlot} {g : finiteRenamingGroup} (k : CancelsOnSteps I g) : CancelsOnSteps I g⁻¹ :=
  (congrArg (rename2 g⁻¹) k).symm.trans (funext fun ω => congrArg (restrictTo I) (g.1.symm_apply_apply ω))

theorem relabel_preserves_independence : translateIndepTransfer := by
  intro Γ E I K K' g hI hK dep swapSupport ind
  have hWittSpec := PrimeCoordinates.Locality.restrict_dependsOn I
  have keep : CancelsOnSteps I g := PrimeCoordinates.Renaming.rename_eq_of_disjoint (PrimeCoordinates.isInvolutiveSwap.renaming swapSupport).1 hI.symm hWittSpec
  have maskedPushforward : Indep (rename2 g E) (restrictTo I) := keep ▸ ind.rename2 g
  have both : DependsOn (pair2 (rename2 g E) (restrictTo I)) ((I ∪ K' : Finset CoordSlot) : Set CoordSlot) := fun _ _ e =>
    Prod.ext (swapSupport.depends_on_rename hI dep e) (hWittSpec fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have pairwise_first_rows_independent := PrimeCoordinates.indep_of_disjoint_supports (PrimeCoordinates.Locality.restrict_dependsOn K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (pairwise_first_rows_independent.box_assoc2 maskedPushforward).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem slope_estimate_of_combined_bounds : ModApproxDisjointSupport := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComponent2, -⟩ := witt_coordinate_laws
  intro σ _ _ q _ V I I' E₀ p hVAux hSeparation hEZero
  obtain ⟨⟨J, hBound⟩, -⟩ := hEZero.1
  obtain ⟨g, K, hK, hex⟩ := PrimeCoordinates.exists_involutive_swap_disjoint (J \ I') (I ∪ I')
  have hRenaming := (PrimeCoordinates.isInvolutiveSwap.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : renameFamily2 g V = V := funext fun α => PrimeCoordinates.Renaming.rename_eq_of_disjoint hRenaming hdisj (hVAux α)
  have hRenamedEvent := hComponent2 q V E₀ p hEZero (fun α => ⟨I', hVAux α⟩) g
  rw [hfix] at hRenamedEvent
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset CoordSlot)) : Set CoordSlot) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hBound
  have hInterDisjoint : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hXMemI := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hXMemI
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hXMemI))
  have hDependsOnInterUnion : DependsOn (fun ω α => rename2 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset CoordSlot)) : Set CoordSlot) :=
    PrimeCoordinates.isInvolutiveSwap.depends_on_rename hex hInterDisjoint hJ'
  refine ⟨fun α => rename2 g (E₀ α), J ∩ I' ∪ K, hRenamedEvent, ?_, fun α ω ω' e => congrFun (hDependsOnInterUnion e) α⟩
  rw [Finset.disjoint_left] at hK hSeparation ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact hSeparation hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem norm_from_zero_centered_action {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    norm2 (W.modularAction g z).center2 = norm2 z.center2 := by
  have e : (W.modularAction g z).center2 = W.modularAction g z.center2 := by rw [Filtration2.center2, W.degree_actOn]; rfl
  rw [e, MetricCone.norm2, MetricCone.norm2, ← (W.isometry_actOn g).dist_eq z.center2 0, W.actOn_zero]

private theorem dist_modularAction_le {K : Type} [Field K] (W : EquivariantModel K) (g : finiteRenamingGroup) (z : W.M.F) :
    dist z (W.modularAction g z) ≤ 2 * norm2 z.center2 := by
  have e : dist z (W.modularAction g z) = dist z.center2 (W.modularAction g z.center2) := by
    rw [← Filtration2.dist_translate_translate z (W.modularAction g z) (-z.mean2)]
    rfl
  have e0 : dist 0 (W.modularAction g z.center2) = norm2 z.center2 := by
    rw [← W.actOn_zero g, (W.isometry_actOn g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.center2 (W.modularAction g z.center2) ≤ dist z.center2 0 + dist 0 (W.modularAction g z.center2) := dist_triangle _ _ _
    _ = 2 * norm2 z.center2 := by rw [e0, two_mul]; rfl

private theorem reduce_centered_norm {A : LocalExpansionData} (P : A.pairConsistencyIndicator) (y : A.M.F) :
    norm2 (A.restrictValue P y).center2 = norm2 y.center2 := by
  change norm2 ((A.restrictValue P y).translate2 (-(A.restrictValue P y).mean2)) = norm2 (y.translate2 (-y.mean2))
  rw [LocalExpansionData.degree_reduce, ← LocalExpansionData.reduce_translate, LocalExpansionData.norm_reduce]

theorem good_primes_lift_holds : nearFixedRelativeStep := by
  intro primeDensityFilter A n S 𝒜 _ _ F I₀ I g y e p m m' to_frame_control free
  refine (primeDensityFilter S).mono ((primeDensityFilter S).and to_frame_control free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.restrictValue P (g • y) = g • A.restrictValue P y := LocalExpansionData.reduce_action P g y
  have hd' : dist (g • A.restrictValue P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (rename2 g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.restrictValue P y) (h • g • A.restrictValue P y) ≤ _ := dist_modularAction_le (A.upper_companion P) h (g • A.restrictValue P y)
    have hc : norm2 (g • A.restrictValue P y).center2 = norm2 y.center2 := (norm_from_zero_centered_action (A.upper_companion P) g (A.restrictValue P y)).trans (reduce_centered_norm P y)
    have h₁ := dist_triangle4 (g • x) (g • A.restrictValue P y) (h • g • A.restrictValue P y) (h • g • x)
    have h₂ : dist (h • g • A.restrictValue P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates
