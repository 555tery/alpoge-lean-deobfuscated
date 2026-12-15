/- Reading edition
Defines derivation conjugation by field automorphisms and proves equivariance of
logarithmic form evaluations, descending a point to the constant field while scaling form
values and preserving valuation integrality.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.D.DescentOfLogFormCombinations
public import P.Consequences.V.ValuationSubringExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialDescentStatement
open Module MvPolynomial

def conjDeriv {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem conjDeriv_apply {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : conjDeriv τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_comp_alg_hom4 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem sum_value_comp_algEquiv (ω : importedLogForms ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.value2 a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.value2 a o z (conjDeriv τ D)) := by
  simp only [map_sum, map_smul, importedLogForms.value2, map_mul, conjDeriv_apply, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (aeval_comp_alg_hom4 ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem value_eq_and_ker_algEquiv (ω : importedLogForms ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {chartIndex4 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.value2 a o' η D =
        ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.value2 a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) (conjDeriv τ D)) := fun i => by
    have := sum_value_comp_algEquiv ω lam τ D chartIndex4 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (conjDeriv τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [sum_value_comp_algEquiv ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) (conjDeriv τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [conjDeriv_apply, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem algebraMap_sum_value (ω : importedLogForms ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.value2 a o z D) = ∑ a, lam i a • ω.value2 a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    FormCombinationDescent.value_map_of_compatible_derivations ω _ o z D D' h]

theorem exists_const_point_value_integral [CharZero k] (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (G : ω.importedGroupLaw)
    (homogeneous_eq_span_variable_pow : ω.Spanning2) (hIS : IntegralDifferenceTransfer)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {chartIndex4 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a chartIndex4 x v = 0) (c : K)
    {chartIdx : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.InChart2 chartIdx η)
    (hEtaMem2 : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (hGenMem : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value2 a chartIdx η D =
        ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.InChart2 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value2 a o' y D') = n • ∑ a, lam i a • ω.value2 a chartIndex4 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        HasIntegralChartWithEmptyBoundary ω.Λ O fun l => algebraMap C K (y l) := by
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
    have e := aeval_comp_alg_hom4 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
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
  have hconj := fun σ D => value_eq_and_ker_algEquiv ω lam hGenMem (τ σ) (hAlgIndep8 σ) D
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
  have hYMem : ∀ l, hKLe5 l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨pairGrading, hFactorEq13⟩ := FieldDerivations.exists_derivation_extension (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 (fun l => algebraMap K L (x l)) pairGrading = 0 := fun i => by
      rw [← algebraMap_sum_value ω lam chartIndex4 x v pairGrading hFactorEq13 i, hxv v i, map_zero]
    have hVal2 : ∀ a, ω.value2 a o' hKLe5 v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← FormCombinationDescent.value_map_of_compatible_derivations ω a o' hKLe5 v pairGrading hFactorEq13, hEvalEq6 pairGrading a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ pairGrading).2 hvx l, mul_zero]
    exact homogeneous_eq_span_variable_pow K o' hKLe5 hyAux (v.restrictScalars k) hVal2 l
  choose y hy using hYMem
  have hYY : (fun l => algebraMap C K (y l)) = hKLe5 := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨hyAux.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact hyAux.2.1)
  · have e := aeval_comp_alg_hom4 (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) hYY).trans (hyAux.2.2 i)
  · intro D D' hDLeftInv i
    obtain ⟨coordinateChart, hDL⟩ := FieldDerivations.exists_derivation_extension (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.value2 a o' y D') =
        ∑ a, lam i a • ω.value2 a o' (fun l => algebraMap C K (y l)) D :=
      algebraMap_sum_value ω lam o' y D' D hDLeftInv i
    rw [e1, hYY, algebraMap_sum_value ω lam o' hKLe5 D coordinateChart hDL i, hsum coordinateChart i, map_nsmul,
      algebraMap_sum_value ω lam chartIndex4 x D coordinateChart hDL i]
  · intro O hE hXIntegral hc
    obtain ⟨O', hOAux⟩ := exists_valuationSubring_comap_eq (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← hOAux] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have hMapMemH : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (hHas4 σ)).2 ⟨chartIdx, hη.1, ?_, fun l => ?_⟩
      · rw [(hRecover σ).2.1]; exact one_ne_zero
      · rw [(hRecover σ).2.1, div_one]
        have := hEtaMem2 (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [hAlgIndep8]
          exact hmem _ (hXIntegral l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, hAlgIndep8, ← map_inv₀]
          exact hmem _ hc
    have hGrowth6 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => hMapMemH σ
    obtain ⟨b, hb, hNonneg6, hbl⟩ := (hH _ _ (G.map_has_coords hρ _ hQLe8)).1 hGrowth6
    rw [hYY]
    refine ⟨b, hb, fun h => hNonneg6 (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← hOAux, ValuationSubring.mem_comap, map_div₀]
    exact this

end ArithmeticResults.LogCotangent2.DifferentialDescentStatement
