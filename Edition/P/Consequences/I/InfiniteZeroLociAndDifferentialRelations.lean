/- Reading edition
Proves infinitude of an evaluation kernel’s zero locus when a coordinate lies outside the
base field and constructs points satisfying prescribed differential relations.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.D.DerivationAnnihilationAndTranslation
public import P.Consequences.P.PointBoundsAndFieldReduction
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial

namespace DifferentialRelationsStatement

theorem infinite_zero_locus_ker_aeval {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with hI3
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have hMemRadical : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases hPoint4 : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := hPoint4
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at hPoint4
    choose! p hp0 hpne using hPoint4
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := hMemRadical.le hq'
    have hqPos2 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at hqPos2
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) hqPos2

variable (S : ProductCompatibility)

theorem infinite_pair_set_of_nonzero_form {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.RationalPoint2 L) (D : Derivation S.E L L) (hD : S.logDerivative D δ ≠ 0) : (S.specialisations δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, hBetaBound8⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (δ : S.ω.RationalPoint2 L)
  have hLogDerivativeEq : ∀ a, S.logDerivative D δ a = S.ω.value2 a o β D := fun a =>
    S.G.sum_term_eq_triple_form S.homogeneous a _ hBetaBound8 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [hLogDerivativeEq a, Pi.zero_apply]
    simp only [importedLogForms.value2]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have hDataZ := infinite_zero_locus_ker_aeval (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with hZDef
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.RationalPoint2 S.E, p.Has2 x ∧ p ∈ S.specialisations δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.RationalPoint2 S.E, p.Has2 x :=
      importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hBetaBound8 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt hPoint4 using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (hPoint4 x hx).2.1) hDataZ
  obtain ⟨hpx, -, hxo⟩ := hPoint4 x hx
  obtain ⟨hpy, -, hyo⟩ := hPoint4 y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.exists_finite_approx_smul hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem exists_point_with_form_relations (pointBoundsFromUniform : FormCombinationDescent) {K : Type} [Field K]
    [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.RationalPoint2 K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.InChart2 o ξ) (hHas : P.Has2 ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (hConstants4 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (hLamLowerBound : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value2 a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.RationalPoint2 K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.logDerivative D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.logDerivative D δ a = n • S.ω.value2 a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have hLogDerivativeEq : ∀ (D' : Derivation S.E K K) a, S.logDerivative D' P a = S.ω.value2 a o ξ D' := fun D' a =>
    S.G.sum_term_eq_triple_form S.homogeneous a _ hHas hξ
  obtain ⟨n, chartIndex3, constantCoords, hn, hPsiEq6, hψ⟩ :=
      pointBoundsFromUniform S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK hConstants4 p
    lam hLamLowerBound
  obtain ⟨ψ, hPsiAux12⟩ : ∃ ψ : S.G.RationalPoint2 C, ψ.Has2 constantCoords :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hPsiEq6.2.2 ⟨chartIndex3,
        hPsiEq6.1, by rw [hPsiEq6.2.1]; exact one_ne_zero⟩
  have hLogDerivativeMap : ∀ (D' : Derivation S.E K K) a,
      S.logDerivative D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D' := fun D' a =>
    S.G.sum_term_eq_triple_form S.homogeneous a _ (S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C K) hPsiAux12)
      (FormCombinationDescent.inChart_map (IsScalarTower.toAlgHom S.k C K) hPsiEq6)
  have hLogDerivativeSub : ∀ (D' : Derivation S.E K K) a,
      S.logDerivative D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.value2 a o ξ D' - S.ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D' := by
    intro D' a
    rw [← hLogDerivativeEq, ← hLogDerivativeMap]
    show S.G.tripleForm S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [hLogDerivativeSub D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨hInCone, Y_three_eq_B_C, hYMem⟩ := FieldDerivations.exists_finite_transcendence_basis (C := C) hK
    obtain ⟨Dc, Datum2, v, hDNe, hD⟩ := DifferentialDescentStatement.exists_deriv_decomp_over_basis hYMem D'
    have hProd : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.value2 a o' z D' =
        ∑ j, D' (algebraMap C K (Y_three_eq_B_C j)) * ∑ a, lam i a • S.ω.value2 a o' z (Datum2 j) +
          ∑ a, lam i a • S.ω.value2 a o' z v := by
      intro z o'
      have hLin2 : ∀ a, S.ω.value2 a o' z D' =
          ∑ j, D' (algebraMap C K (Y_three_eq_B_C j)) * S.ω.value2 a o' z (Datum2 j) + S.ω.value2 a o' z v := by
        intro a
        simp only [importedLogForms.value2]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [hLin2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have hSumCoord : ∑ a, lam i a • S.ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [importedLogForms.value2, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [hProd, hProd, hSumCoord, hLamLowerBound v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← DifferentialDescentStatement.algebraMap_sum_value S.ω lam chartIndex3 constantCoords (Dc j) (Datum2 j)
        (hDNe j) i, hψ (Datum2 j) (Dc j) (hDNe j) i,
      mul_smul_comm]
  · have hPsiNonneg : S.ω.value2 a chartIndex3 (fun l => algebraMap C K (constantCoords l)) D = 0 := by
      simp only [importedLogForms.value2]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (constantCoords l).2)
    rw [hLogDerivativeSub, hPsiNonneg, sub_zero]

end DifferentialRelationsStatement

open DifferentialRelationsStatement PointRelationConstruction.TranslationInvariance in
theorem differential_relations_result : DifferentialRelationsStatement := by
  intro CK pointBoundsFromUniform ua_mem_univ S K _ _ _ _ P hP D hD0 hRestrict10
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, hHas, hK⟩ := hP
  have hLogDerivativeEq : ∀ (D' : Derivation S.E K K) a, S.logDerivative D' P a = S.ω.value2 a o ξ D' := fun D' a =>
    S.G.sum_term_eq_triple_form S.homogeneous a _ hHas hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, hCK2, hCompMem⟩ := hCK
  have hPreserves : PreservesFormImage (fun (D' : Derivation S.E K K) a => S.ω.value2 a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.value2 a o ξ D') = fun D' => S.logDerivative D' P :=
      funext fun D' => funext fun a => (hLogDerivativeEq D' a).symm
    rw [e]
    exact hRestrict10
  have hConstants4 : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := hCompMem f fun D' hD' => by
      obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D' fun c => (hCK2 D').1 hD' c c.2
      rw [← hWitness]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, hSpan, hKer⟩ := S.exists_derivation_value_basis P
  have hKernelIffSpan : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := hKer S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have hMapEq12 : ∀ (alpha2 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, alpha2 a * t a = 0 →
      ∑ a, alpha2 a • algebraMap S.E K (t a) = 0 := fun alpha2 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have hLamLowerBound : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value2 a o ξ v = 0 := by
    intro v i
    have hWitness : PreservesFormImage (fun (D' : Derivation S.E K K) a => S.ω.value2 a o ξ D') (v.restrictScalars S.E) :=
      (hCK2 _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, hWitness, rfl⟩
    refine annihilates_span_of_annihilates (lam i) _ (fun j => hMapEq12 _ _ ?_) hw
    obtain ⟨levelExponent, -, hDiffAux2⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have hDerivEval4 : ∀ a, S.logDerivative levelExponent P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [hLogDerivativeEq]
      exact congrFun hDiffAux2 a
    exact (hKernelIffSpan _).2 ((hSpan (e₁ j)).1 ⟨levelExponent, funext hDerivEval4⟩) i
  obtain ⟨n, δ, hn, hDeltaSpecPoint, hKey9⟩ := exists_point_with_form_relations S pointBoundsFromUniform P hξ
      hHas hK C hConstants4 lam hLamLowerBound
  have hUsesSteps : S.UsesStepsOf P δ := by
    intro alpha2 hLamEq D'
    refine annihilates_span_of_annihilates alpha2 _ (fun j => hMapEq12 _ _ ?_) ((hKer K _).1 (hDeltaSpecPoint D'))
    exact hLamEq (e j) ((hSpan (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have hNonzero : S.logDerivative D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.value2 a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [hKey9 D ((hCK2 D).1 hPreserves) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have hXiNeZero := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hXiNeZero l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := infinite_pair_set_of_nonzero_form S δ D hNonzero
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := ua_mem_univ S K K P δ ⟨o, ξ, hξ, hHas, hK⟩ hUsesSteps
  haveI : Infinite (S.specialisations δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.specialisations δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.specialisationStabilizer P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end ArithmeticResults.LogCotangent2
