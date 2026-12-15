/- Reading edition
Combines effective size estimates and a subgroup hypothesis to obtain a lifted bound for a
point equipped with chart coordinates and basis data.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.B.BoundedExponentForTranslationStabilizers
public import P.Consequences.F.FiniteConstantsForArithmeticInvariance
public import P.Consequences.C.ChartFieldsAndDivisibleSpecializations
public import P.Consequences.I.InvariantParametersForAlgebraicity
public import P.Consequences.T.TransferBoundsToChartBasis
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open ArithmeticCore.V.Vojta UniformFrameExistenceStatement

theorem lift_bound_for_point_with_basis : UniformFrameExistenceStatement := by
  intro _ G G' hIndexJ hT hGEstimate2 hFP hConst S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : Good G := hIndexJ.1
  have hLift2 : Lift G G' := hIndexJ.lift
  obtain ⟨_, hData4, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hData4.2.2.2.1
  have hGenusLe : S.ω.g ≤ g := hData4.2.2.2.2.2.1
  have hInd2 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hLift2.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := hGEstimate2 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, hEtaLe4, -, hδ, hH, hCompat3, hDeltaS⟩ :=
    hFP S (G g) θ (hS.mono (hG.lowerTail g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).Has2 fun l => f (η l) := S.G.map_has_coords S.homogeneous f hQ
  have hEtaSpec6 : S.ω.InChart2 o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have hEtaBound12 : ∀ l, AlgOfSize2 (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    alg_of_size_over_chart_basis hG hT hbasis Γ (hEtaLe4 l)
  obtain ⟨a, w, hw, hfix, hAtomCount2⟩ := exists_invariant_alg_parameters hG hT hS hP hbasis Γ
  have hEtaSize2 : ∀ l, AlgOfSize2 (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    hAtomCount2 _ (η l) (hG.le_growth_iterate 3 g) (hEtaBound12 l)
  obtain ⟨n, hnNonneg, hnle, hAbsBound3⟩ := exists_nsmul_mem_of_stabilizer_factorial_bound P hw hfix hQf hEtaSize2 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.iterate_mono_step 40 le_rfl
  have hn : n ≤ G' g := by
    refine hInd2 (i := 45) (hnle.trans (hG.factorial_le_growth (hG.twice_pow_le hM ?_))) (by norm_num)
    exact hr.trans (hG.le_growth_iterate 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.val_add_le (i := 0) le_rfl le_rfl
  have hDoubleLeIterate : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.val_add_le (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := exists_constants_fixing_specialisations hConst (hP.mono (by omega : g ≤ 2 * g))
      (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have hGLePow : g ≤ G (G g) := (hG.lowerTail g).le.trans (hG.lowerTail (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := exists_constants_fixing_specialisations hConst (hDeltaS.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : BoundedExceptionalSet (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.val_prod_le_add (i := 1) hp (hGenusLe.trans (hG.le_growth_iterate 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.lamSpec i c).1.mono (hG.le_growth_iterate 1 (G g))
  have hV : BoundedExceptionalSet (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.union2 hV₂).union2 hV₃).mono (hInd2 (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.growth_le_step h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.growth_le_step hDoubleLeIterate) (by norm_num)
    have e3 : G^[2] g ≤ G^[5] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
    have hBlockUpperRight := hG.val_add_le e1 e2
    have hGrowthCompare := hG.val_add_le (hG.up hBlockUpperRight (le_refl 6)) (hG.up e3 (by norm_num : 5 ≤ 6))
    exact hGrowthCompare
  have hVanishCriterion : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.logDerivative D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have hFixedAction : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.specialisations P ↔ S.act2 τ x ∈ S.specialisations P) ∧ (x ∈ H ↔ S.act2 τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (hInd2 (i := 0) le_rfl (by norm_num))
      basis := hbasis
      has_transfer := ⟨hEtaSpec6, hQf, fun l => (hEtaBound12 l).mono (hInd2 le_rfl (by norm_num))⟩
      hHyp3 := hH
      size_sub_le := ⟨o', b, T', hDeltaS.mono (hInd2 (i := 2) le_rfl (by norm_num))⟩
      le := hCompat3
      exists_semiabelian_pow_eq := divisible_of_specialisations_eq_group _ hH
      index := ⟨hnNonneg, hn, hAbsBound3⟩
      constants := ⟨hV, hp.trans (hInd2 (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      mapColumn := hVanishCriterion
      has_finite_field_model := hFixedAction }⟩

end ArithmeticResults.LogCotangent2
