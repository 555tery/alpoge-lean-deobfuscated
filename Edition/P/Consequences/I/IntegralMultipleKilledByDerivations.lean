/- Reading edition
Assuming a differential lifting property, produces a nonzero integer n and a point Ψ such
that Ψ − n·Z is controlled by Y and its chart coordinates are annihilated by the relevant
derivations.
-/

module
public import P.Consequences.D.DerivationwiseStepRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PointRelationConstruction
open MvPolynomial

private theorem exists_point_with_scaled_log_values {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (G : ω.importedGroupLaw)
    (homogeneous_eq_span_variable_pow : ω.Spanning2) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {chartIndex4 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {chartIdx : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.InChart2 chartIdx η)
    (hGenMem : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value2 a chartIdx η D =
        ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.RationalPoint2 K), 0 < n ∧ ω.InChart2 o' y ∧ Q.Has2 y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value2 a o' y D = n • ∑ a, lam i a • ω.value2 a chartIndex4 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 x D = 0) → ∀ l, D (y l) = 0 := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.InChart2 chartIdx η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := DifferentialDescentStatement.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hη₁.2.2
    ⟨chartIdx, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := FormCombinationDescent.exists_trace_point hρ G (C := K) (P₁ : G.RationalPoint2 K₁)
  obtain ⟨o', hKLe5, hyAux, hQLe8⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (Q : ω.RationalPoint2 K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ hAlgIndep8 hEtaCompat using hτ
  have hconj := fun σ D => DifferentialDescentStatement.value_eq_and_ker_algEquiv ω lam hGenMem (τ σ) (hAlgIndep8 σ) D
  have hHas4 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).Has2 fun l => τ σ (η l) := fun σ => by
    have h := G.map_has_coords hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => hEtaCompat σ l
    rwa [e] at h
  have hRecover : ∀ σ : K₁ →ₐ[K] L, ω.InChart2 chartIdx fun l => τ σ (η l) := fun σ =>
    FormCombinationDescent.inChart_map (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have hEvalEq6 : ∀ (coordinateChart : Derivation E L L) a, ω.value2 a o' (fun l => algebraMap K L (hKLe5 l)) coordinateChart =
      ∑ σ : K₁ →ₐ[K] L, ω.value2 a chartIdx (fun l => τ σ (η l)) coordinateChart := by
    intro coordinateChart a
    have h1 := G.sum_term_eq_triple_form hρ a (coordinateChart.restrictScalars k) (G.map_has_coords hρ (IsScalarTower.toAlgHom k K L) hQLe8)
      (FormCombinationDescent.inChart_map _ hyAux)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.sum_term_eq_triple_form hρ a (coordinateChart.restrictScalars k) (hHas4 σ) (hRecover σ)
  have hsum : ∀ (coordinateChart : Derivation E L L) i, ∑ a, lam i a • ω.value2 a o' (fun l => algebraMap K L (hKLe5 l)) coordinateChart =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) coordinateChart := by
    intro coordinateChart i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value2 a chartIdx (fun l => τ σ (η l)) coordinateChart := by
          simp only [hEvalEq6, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) coordinateChart :=
          Finset.sum_congr rfl fun σ _ => (hconj σ coordinateChart).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', hKLe5, Q, Fintype.card_pos, hyAux, hQLe8, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨coordinateChart, hDL⟩ := FieldDerivations.exists_derivation_extension (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [DifferentialDescentStatement.algebraMap_sum_value ω lam o' hKLe5 D coordinateChart hDL i, hsum coordinateChart i, map_nsmul,
      DifferentialDescentStatement.algebraMap_sum_value ω lam chartIndex4 x D coordinateChart hDL i]
  · obtain ⟨coordinateChart, hDL⟩ := FieldDerivations.exists_derivation_extension (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) coordinateChart = 0 := fun i => by
      rw [← DifferentialDescentStatement.algebraMap_sum_value ω lam chartIndex4 x D coordinateChart hDL i, hD i, map_zero]
    have hVal2 : ∀ a, ω.value2 a o' hKLe5 D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← FormCombinationDescent.value_map_of_compatible_derivations ω a o' hKLe5 D coordinateChart hDL, hEvalEq6 coordinateChart a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ coordinateChart).2 hvx l, mul_zero]
    exact homogeneous_eq_span_variable_pow K o' hKLe5 hyAux (D.restrictScalars k) hVal2 l

variable (S : ProductCompatibility)

private theorem log_derivative_eq_value {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.RationalPoint2 L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.Has2 x)
    (ho : S.ω.InChart2 o x) (a : Fin S.ω.g) : S.logDerivative D P a = S.ω.value2 a o x D :=
  S.G.sum_term_eq_triple_form S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem exists_descended_point (SL : IntegralDifferentialLift) (Y : S.G.RationalPoint2 K) (hY : S.Generates2 Y) (hYLe3 : S.UsesStepsOf Y Y) (Z : S.G.RationalPoint2 K₀)
    (hDataZ : S.Generates2 Z) :
    ∃ (n : ℕ) (Ψ : S.G.RationalPoint2 K₀), n ≠ 0 ∧ S.UsesStepsOf Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.Has2 y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, UsesStepsAt S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, hSpan, hKer⟩ := S.exists_derivation_value_basis Y
  have hKernelIffSpan : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := hKer S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have hcSpec : ∀ v : Fin S.ω.g → S.E, (∃ D, S.logDerivative D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v hWitness => (hKernelIffSpan v).2 ((hSpan v).1 hWitness)
  obtain ⟨hBlockBVal, β, hβ, hBetaFactor⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (Y : S.ω.RationalPoint2 K)
  obtain ⟨o, ξ, hξ, hXiCoords, hadj⟩ := hDataZ
  obtain ⟨q, hq, hsAux7⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (hKernelIffSpan t).1 ht) hBlockBVal β hβ
    (fun D i => by
      have h := hYLe3 (lam i) (fun v hWitness => hcSpec v hWitness i) D
      simpa only [log_derivative_eq_value S D hBetaFactor hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (hSpan (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (log_derivative_eq_value S D hBetaFactor hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have hRealization : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    DifferentialDescentStatement.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨chartIdx, η, hη, -, hGenMem⟩ := hsAux7 (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [hRealization, h, map_zero]) (by rw [hRealization]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, hQLe8, hsum, hVanish2⟩ := exists_point_with_scaled_log_values S.homogeneous S.G S.spanning lam hη hGenMem
  refine ⟨n, Q, hn.ne', fun alpha2 hLamEq D => ?_, o', y, hQLe8, hy.2.1, fun D hD l => hVanish2 D (fun i => ?_) l⟩
  · have hw : ∀ a, S.logDerivative D (Q - n • Z) a = S.ω.value2 a o' y D - n • S.ω.value2 a o ξ D := fun a => by
      show S.G.tripleForm S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (log_derivative_eq_value S D hQLe8 hy a) (congrArg _ (log_derivative_eq_value S D hXiCoords hξ a))
    have hLogDerivSum2 : ∀ i, ∑ a, lam i a • S.logDerivative D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have hLinearRel := (hKer K₀ _).1 hLogDerivSum2
    generalize S.logDerivative D (Q - n • Z) = w₀ at hLinearRel ⊢
    induction hLinearRel using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := hLamEq (e j) ((hSpan (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v hWitness => hcSpec v hWitness i)
    simpa only [log_derivative_eq_value S D hXiCoords hξ] using h

end ArithmeticResults.LogCotangent2.PointRelationConstruction
