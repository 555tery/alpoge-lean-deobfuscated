/- Reading edition
Constructs algebraically independent parameters fixed by automorphisms translating a point
by constants and transfers algebraicity bounds to them using forty growth iterations.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.L.LogFormRangeAndDerivationBases
public import P.Consequences.L.LogDerivativeBaseChange

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
open ArithmeticCore.V.Vojta

section Conj
variable {S : ProductCompatibility} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def conjugateDerivation (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem logDerivative_conjugateDerivation_map (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q :
    S.G.RationalPoint2 Ω) (b : Fin S.ω.g) :
    S.logDerivative (conjugateDerivation σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.logDerivative D Q b) :=
  S.G.invariant_form_map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((conjugateDerivation σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem logDerivative_add (D : Derivation S.E Ω Ω) (A B : S.G.RationalPoint2 Ω) :
    S.logDerivative D (A + B) = S.logDerivative D A + S.logDerivative D B := by
  funext a
  simp [ProductCompatibility.logDerivative, map_add]

end Conj

open DifferentialBasisReduction in
theorem exists_invariant_alg_parameters {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {S : ProductCompatibility} {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
        [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PointOfSize g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.DifferentialBasisData (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.RationalPoint2 S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → AlgOfSize2 m (fun t : T => ξ t) (algebraMap C Ω x) →
        AlgOfSize2 (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, hHas4, -, hAtomCount2⟩ := hP
  obtain ⟨_, hData6, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hData6.2.2.2.1
  have hL : Size2.BoxEstimates G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hPowLeT : IsTranscendenceBasis ℚ (fun t : T => ξ t) := isTranscendenceBasis_rat_of_algebraic hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := hPowLeT.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have hInd2 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.add_le_iterate 1 g).trans (hG.iterate_growth_le_tower hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_growth_iterate k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have hThetaMem5 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hXiMem7 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.add_two_le_growth g; omega
  obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize2 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine deriv_mem_and_algOfSize hL hy₁ (g := G g) (hInd2 1 le_rfl (by omega)) K0 (fun s => hXiMem7 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (hXiMem7 l) ((hAtomCount2 l).mono (hG.lowerTail g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize2 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ hg3 (mul_zero 0)⟩
  let lowerUnit := ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ
  have hLogDerivativeEq : ∀ D, S.logDerivative D P = lowerUnit D := point_value_eq_chart_linear_map S hHas4 hch
  have hV₁ : ∀ (t : T) a, S.logDerivative (b t) P a ∈ K0 ∧
      AlgOfSize2 (G^[2] (G (G g))) (fun t : T => ξ t) (S.logDerivative (b t) P a) := by
    intro t a
    have h := log_form_value_mem_and_alg_of_size hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 hThetaMem5 o ξ
      (fun l => ⟨hXiMem7 l, (hAtomCount2 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [hLogDerivativeEq]
    exact h
  have hDerivationExpansion2 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    derivation_eq_sum_of_dual_basis hbasis (fun t => b t) hb D
  have hrange : LinearMap.range lowerUnit = Submodule.span Ω (Set.range fun (t : T) a => S.logDerivative (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [hDerivationExpansion2 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hLogDerivativeEq]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [hLogDerivativeEq]⟩
  obtain ⟨q, e, hMatrixAux8, he, hδ, homogeneous_eq_span_variable_pow⟩ := FieldDerivations.exists_coordinate_basis
      (LinearMap.range lowerUnit)
  obtain ⟨-, hY⟩ := pivot_basis_mem_and_alg_of_size hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.logDerivative (b t) P a) (hInd2 4 (by norm_num) (by omega)) hV₁ e hMatrixAux8
    (fun s => by rw [← hrange]; exact he s) hδ (fun v hWitness => homogeneous_eq_span_variable_pow v (by rw [hrange]; exact hWitness))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    exists_transcendenceBasis_exchange (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T hPowLeT
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have hwSpec4 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have hAlg3 : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have hDerivationAction : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (hAlg3 s a')
  have hDerivationVanishes : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => FieldDerivations.derivation_eq_zero_of_isAlgebraic D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((log_form_range_pivot_expansion S hHas4 hch e hMatrixAux8 he hδ
          homogeneous_eq_span_variable_pow D').2 fun s a' => ?_) i
      rw [hD']
      exact hDerivationAction D hD s a'
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have hAlgebraic17 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine FieldDerivations.isAlgebraic_of_derivations_zero fun D => ?_
      have hwMem : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact hDerivationVanishes (D.restrictScalars ℚ) hwMem x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.RationalPoint2 S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range lowerUnit, (fun a' => τ (v a')) ∈ LinearMap.range lowerUnit := by
      rintro _ ⟨D, rfl⟩
      refine ⟨conjugateDerivation τ D, funext fun a' => ?_⟩
      rw [← hLogDerivativeEq (conjugateDerivation τ D), ← hLogDerivativeEq D]
      have h1 := logDerivative_conjugateDerivation_map τ D P a'
      rw [hτ, logDerivative_add, ProductCompatibility.LogDerivativeBaseChange.log_derivative_const, add_zero] at h1
      exact h1
    intro s a'
    have hDualEval3 : ∀ s', τ (e s (hMatrixAux8 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (homogeneous_eq_span_variable_pow _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, hDualEval3, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → AlgOfSize2 (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.iterate_growth_le_tower (by norm_num) hgm)
  refine ⟨a, w, hwSpec4, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have hSpecial2 := hG.add_le_iterate 8 m
  have hD := (hL.2.2.1 : Size2.HasTranscendenceBound G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.le_growth_iterate 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((hwSpec4.option_iff_transcendental _).1 h) (hAlgebraic17 x)
  have hLowerBound28 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  exact AlgOfSize2.mono hLowerBound28 hD

end ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
