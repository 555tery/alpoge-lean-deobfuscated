/- Reading edition
Combines bounds on algebraic coordinates and leading coefficients with arithmetic
conjugation to derive integrality from normalised translates where a polynomial evaluates
to a unit.
-/

module
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.S.StabilizerClosureSpecialization
public import P.Consequences.T.TranscendentalAutomorphismOrbits
public import P.Consequences.C.ConjugationOfLogDerivativeConstraints
public import P.Consequences.Z.ZariskiDominationUnderSubtraction
public import P.Consequences.D.DifferentialBasisAlgebraicRootBound
public import P.Consequences.B.BoundedRootsOfConjugateDifferences

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

namespace IntegralApproximationReduction

private theorem dataAndLawsOfSize_of_le {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) :
    S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5.mono h, hRelBound4⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem point_data_of_size_mono {S : ProductCompatibility} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.RationalPoint2 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.PointOfSize g δ o b T) : S.PointOfSize g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem map_symm_map_point {S : ProductCompatibility} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.RationalPoint2 L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.map_map2 S.homogeneous]
  refine importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (importedLogForms.RationalPoint2.has_rep a)) ?_
  convert importedLogForms.RationalPoint2.has_rep a using 1
  funext l
  simp

theorem map_sub_arithmetic_translate {S : ProductCompatibility} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.RationalPoint2 Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.Has2 ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.RationalPoint2 S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.act2 τ s)) =
      P - S.const Ω (S.act2 (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.arithmeticAction_mul_apply, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.map_map2 S.homogeneous, S.G.map_map2 S.homogeneous, hc]


theorem normalized_rep_unique {S : ProductCompatibility} {L : Type} [Field L] [Algebra S.k L] {a : S.G.RationalPoint2 L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.Has2 x) (hy : a.Has2 y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_finite_approx_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem log_derivative_sub {S : ProductCompatibility} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.RationalPoint2 K) :
    S.logDerivative D (A - B) = S.logDerivative D A - S.logDerivative D B := by
  funext a
  simp [ProductCompatibility.logDerivative, map_sub]

private theorem log_derivative_const {S : ProductCompatibility} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.RationalPoint2 S.E) : S.logDerivative D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous p
  have hm := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.InChart2 o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.tripleForm S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.sum_term_eq_triple_form S.homogeneous b _ hm hfo]
  simp [importedLogForms.value2]

private theorem uses_steps_of_specialisation (hAC : UsesStepsOfStabilizerClosure) {S : ProductCompatibility} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.RationalPoint2 Ω} {H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hH : S.specialisations δ = H) (hCompat3 : H ≤ S.specialisationStabilizer P) (hε : δ.Specialises2 S.E ε) : S.UsesStepsOf P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_generating_model P
  have hst : S.specialisationStabilizer P = S.specialisationStabilizer P₀ := by
    rw [← hP₀, ProductCompatibility.specialisationStabilizer, ProductCompatibility.specialisationStabilizer, S.locus_map_eq]
  have hClosed4 : S.zariskiDominated (S.specialisationStabilizer P₀) ε := by
    have h1 := (S.locus_vanishing_iff_specialises δ ε).2 hε
    rw [hH] at h1
    intro q e hq hEvalZero
    exact h1 q e hq fun p hp => hEvalZero p (hst ▸ hCompat3 hp)
  have key : S.UsesStepsOf (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [ProductCompatibility.UsesStepsOf, S.exists_derivation_map_iff] using hAC S K₀ Ω P₀ ε hgen hClosed4
  rwa [hP₀] at key

private theorem algOfSize_of_algebraMap {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : AlgOfSize2 m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : AlgOfSize2 m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, map_aeval_int5]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem algOfSize_of_map_fixing_parameters {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : AlgOfSize2 m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : AlgOfSize2 m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := map_aeval_int5 (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, map_aeval_int5]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem bounded_prod_leadingCoeff {G : ℕ → ℕ} (hG : Good G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, UnivariateCoefficientBound (G^[2] g) (R l)) :
    Bounded2 (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := Bounded2.abelianProd Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem integral_of_arithmetic_translates {G : ℕ → ℕ} (hAC : UsesStepsOfStabilizerClosure) (hG : Good G) (hT : QuantitativeInputs G) (hRS : AlgebraicRootSizeBound G)
    (hFP : BoundedSubgroupDecomposition G) (hSLe7 : BoundedDifferenceEquations G)
    (S : ProductCompatibility) (g : ℕ) (θ : S.k) (hS : S.DataAndLawsOfSize g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (hZNondeg : S.specialisations Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.DifferentialBasisData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.RationalPoint2 S.E) (gens8 : Fin (S.r + 1) → S.E), s.Has2 gens8 →
        (∀ l, Exceptional2 (G^[4] g) fun _ : Unit => gens8 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.act2 τ s)).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.RationalPoint2 Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.RationalPoint2 C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.InChart2 o' y ∧ a'.Has2 y ∧
              ∀ l, AlgOfSize2 (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.logDerivative D a b = ∑ b, Γ.lam i b • S.logDerivative D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.act2 τ s)).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.Has2 x ∧ HasIntegralChartWithEmptyBoundary S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, hCompat3, hDeltaS⟩ := hFP S g θ hS Ω C P o ξ Γ
  have hgLe : g ≤ G g := (hG.lowerTail g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, hsAux7⟩ :=
    hSLe7 S (G g) θ (dataAndLawsOfSize_of_le hgLe hS) K₀ Z chartIndex4 ζ T₀ (point_data_of_size_mono hgLe hDataZ) hZNondeg Ω δ o' b T hDeltaS
  have hSqBound : ∀ l, UnivariateCoefficientBound (G^[2] g) (R l) := fun l => (hR l).1
  have hLogEq : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, bounded_prod_leadingCoeff hG hLogEq R hSqBound, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s gens8 hs hBoundE2 hStepError
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.RationalPoint2 Ω := fun τ => P - S.const Ω (S.act2 τ s) with hX
  set BoxRow : (S.E ≃ₐ[S.k] S.E) → Set (S.G.RationalPoint2 Ω) := fun τ =>
    {a | κ.Specialises2 S.E a ∧ δ.Specialises2 S.E (X τ - a) ∧ ∃ y, a.Has2 y ∧ y chartIndex4 = 1}
  set firstRadius : Set (S.G.RationalPoint2 Ω) := {a | ∃ τ y, a.Has2 y ∧ y chartIndex4 = 1 ∧ ∀ x, (X τ).Has2 x → x chartIndex4 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.RationalPoint2 Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ BoxRow τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have hRowsSubset : ∀ τ, BoxRow τ ⊆ firstRadius := by
    rintro τ a ⟨hKappaAtA, hDeltaA, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (hsAux7 Ω (X τ) x hx hxo).1 a y hKappaAtA hDeltaA hay hyo l⟩
  have hFixCoords : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ firstRadius,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ firstRadius := by
    rintro σ hσ a ⟨τ, y, hay, hyo, hRoot5⟩
    have hSigmaAux12 := map_sub_arithmetic_translate Γ.has_transfer σ hσ s
    have hMapSymm2 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => map_symm_map_point σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.map_has_coords S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).Has2 fun l => σ.symm (x l) := by
      rw [← hMapSymm2 τ, hSigmaAux12 τ]
      exact S.G.map_has_coords S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (hRoot5 _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have hOrbitSubset : A' ⊆ firstRadius := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact hFixCoords σ hσ a₀ (hRowsSubset τ ha₀)
  obtain ⟨hCoordsFinite, hCoordsCard⟩ : firstRadius.Finite ∧ firstRadius.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := exists_bounded_conjugate_root_set P hs hBoundE2 chartIndex4 R (fun l => (hSqBound l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := hStepError τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.RationalPoint2 Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.Has2 y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ firstRadius, a.Has2 (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, hRoot5⟩
      have h : ∃ y, a.Has2 y ∧ y ∈ U := ⟨y, hay, hU τ y hRoot5⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f firstRadius U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f firstRadius := fun a ha a' ha' e =>
      importedLogForms.RationalPoint2.Has2.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (iterate_pow_mul_iterate_pow_le_iterate hG hLogEq)
  have hOrbitFinite3 : A'.Finite := hCoordsFinite.subset hOrbitSubset
  have hInitial14 : (BoxRow 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := hStepError 1
    obtain ⟨a, y, hKappaAtA, hDeltaA, hay, hyo⟩ := (hsAux7 Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, hKappaAtA, hDeltaA, y, hay, hyo⟩
  have hRowsFinite : ∀ τ, (BoxRow τ).Finite := fun τ => hCoordsFinite.subset (hRowsSubset τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have hDominated2 : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) δ := by
    have h1 := (S.locus_vanishing_iff_specialises δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have hHLe4 : ∀ h ∈ H, h ∈ S.specialisationStabilizer δ := fun h hh => (S.mem_stabilizer_iff2 δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ BoxRow τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ BoxRow τ := by
    rintro τ φ a ⟨hKappaAtA, hDeltaA, y, hay, hyo⟩
    set liftMap5 : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with hPhiCompat5
    refine ⟨hKappaAtA.trans (importedLogForms.RationalPoint2.specialises_of_common_coordinates (AlgHom.id S.E Ω) Function.injective_id liftMap5 a.1.rep
      (importedLogForms.RationalPoint2.has_rep a) (S.G.map_has_coords S.homogeneous (liftMap5.restrictScalars S.k) (importedLogForms.RationalPoint2.has_rep a))),
      ?_, fun l => φ (y l), S.G.map_has_coords S.homogeneous (liftMap5.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (X τ - a) := by
      have h1 := (S.locus_vanishing_iff_specialises δ _).2 hDeltaA
      rwa [hH] at h1
    have hClosed4 : S.zariskiDominated (S.specialisationStabilizer δ) (X τ - a - δ) := by
      intro q e hq hEvalZero
      exact ZariskiDominationSubtraction.zariskiDominated_sub S H hε hDominated2 q e hq fun p hp => hEvalZero p (hHLe4 p hp)
    have key := UsesStepsOfStabilizerClosure.specialises_add_of_stabilizer_closure S δ (X τ - a - δ) hClosed4 (AlgHom.id S.E Ω) liftMap5
    have auxiliaryBlockCompatibility : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (importedLogForms.RationalPoint2.has_rep δ)) (importedLogForms.RationalPoint2.has_rep δ)
    have hMapSymm : S.G.map S.homogeneous (liftMap5.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (liftMap5.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.map_map2 S.homogeneous, e]
    have hFactor20 : S.G.map S.homogeneous (liftMap5.restrictScalars S.k) (S.const Ω (S.act2 τ s)) =
        S.const Ω (S.act2 τ s) := by
      change S.G.map S.homogeneous (liftMap5.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (liftMap5.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => liftMap5.commutes e
      rw [S.G.map_map2 S.homogeneous, e]
    rw [auxiliaryBlockCompatibility, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, hFactor20, hPQ, map_add, hMapSymm]
    abel
  have hOver : ∀ τ, ∀ a ∈ BoxRow τ, ∃ (a' : S.G.RationalPoint2 C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.InChart2 chartIndex4 y ∧ a'.Has2 y ∧
        ∀ l, AlgOfSize2 (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨hKappaAtA, hDeltaA, y, hay, hyo⟩ := ha
    let c : S.G.RationalPoint2 Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.Has2 y' ∧ y' chartIndex4 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.Has2 y' → y' chartIndex4 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.Has2 y' ∧ y' chartIndex4 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact normalized_rep_unique (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have hYMem : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine mem_range_of_finite_orbit Γ.u Γ.closure (y l) (((hRowsFinite τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨hKappaAtA, hDeltaA, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.map_has_coords S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using hYMem
    have hι := (algebraMap C Ω).injective
    have hYY : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have hYPrimeChart : S.ω.InChart2 chartIndex4 y' := ⟨hDataZ.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
      simp only [hYY]
      exact hay.satisfies_equations S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.RationalPoint2 C, a'.Has2 y' :=
      importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hYPrimeChart.2.2 ⟨chartIndex4, hDataZ.1.1, by rw [hYPrimeChart.2.1]; exact one_ne_zero⟩
    have hMapEq12 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').Has2 y := by
      have h1 := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [hYY] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := hStepError τ
    have hsBound8 : (S.act2 τ s).Has2 fun l => τ (gens8 l) := S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', importedLogForms.RationalPoint2.Has2.ext hay hMapEq12, hYPrimeChart, ha', fun l => ?_⟩
    have h := algOfSize_root_of_bounded_coeffs hG hT hRS hS Γ hsBound8 (fun l => exceptional_singleton_alg_equiv τ (hBoundE2 l)) hx hxo (R l) (hSqBound l)
      (hlc x hq l) ((hsAux7 Ω (X τ) x hx hxo).1 a y hKappaAtA hDeltaA hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (algOfSize_of_algebraMap h).mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hRowDerivations : ∀ τ, ∀ a ∈ BoxRow τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.logDerivative D a b = ∑ b, Γ.lam i b • S.logDerivative D P b := by
    rintro τ a ⟨-, hDeltaA, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.logDerivative D (X τ - a) b = 0 :=
      uses_steps_of_specialisation hAC hH hCompat3 hDeltaA (Γ.lam i) (fun v hWitness => (Γ.constant v).2 hWitness i) D
    have e : a = P - S.const Ω (S.act2 τ s) - (X τ - a) := by simp [hX]
    rw [e, log_derivative_sub, log_derivative_sub, log_derivative_const]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have hChartTransport : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.RationalPoint2 C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.InChart2 o' y → a'.Has2 y → (∀ l, AlgOfSize2 (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.RationalPoint2 C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.InChart2 o' y' ∧ a''.Has2 y' ∧
          ∀ l, AlgOfSize2 (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy hChartCoord hBoundE2
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          map_aeval_int5]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have hYMem : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using hYMem
    have hι := (algebraMap C Ω).injective
    have hzAux : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have hInput5 : S.ω.InChart2 o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
      simp only [hzAux]
      rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.RationalPoint2 C, a''.Has2 z :=
      importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hInput5.2.2 ⟨o', hInput5.1, by rw [hInput5.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, hInput5, ha'', fun l => algOfSize_of_map_fixing_parameters (σ : Ω →+* Ω) (hBoundE2 l) (hz l) hu⟩
    refine importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (S.G.map_has_coords S.homogeneous _ hChartCoord)) ?_
    have h1 := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [hzAux] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ firstRadius, ∃ x, a.Has2 x ∧ HasIntegralChartWithEmptyBoundary S.ω.Λ O x := by
    rintro O - hValuation8 a ⟨τ, y, hay, hyo, hRoot5⟩
    obtain ⟨x, hx, hxo, hqPos2, hXIntegral, hMemO2⟩ := hValuation8 τ
    have hCAux8 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (hXIntegral i)
    have hNonzero : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x hqPos2
    have hInvLeadingCoeffMem : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => hNonzero j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ hMemO2 (O.toSubring.prod_mem fun j _ => hCAux8 _)
    have hY5 : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hNonzero l)
      refine root_mem_of_leading_coeff_unit O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact hInvLeadingCoeffMem l)
        (by rw [hlm]; exact hNonzero l) ?_
      · rw [Polynomial.coeff_map]
        exact hCAux8 _
      · rw [Polynomial.eval_map]
        exact hRoot5 x hx hxo l
    exact ⟨y, hay, chartIndex4, hDataZ.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact hY5 l⟩
  have hrefl : ∀ a : S.G.RationalPoint2 Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (importedLogForms.RationalPoint2.has_rep a))
      (importedLogForms.RationalPoint2.has_rep a)
  refine ⟨hOrbitFinite3.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hInitial14
    exact ⟨a, hOrbitFinite3.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' hOrbitFinite3]
    exact (Set.ncard_le_ncard hOrbitSubset hCoordsFinite).trans hCoordsCard
  · intro σ hσ a ha
    rw [hOrbitFinite3.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.map_map2 S.homogeneous]
    rfl
  · intro a ha
    rw [hOrbitFinite3.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, hChartCoord, hBoundE2⟩ := hOver τ a₀ ha₀
    obtain ⟨a'', y', e, hy', hChartCoordPrime, hInjLoc⟩ := hChartTransport σ hσ a' chartIndex4 y hy hChartCoord hBoundE2
    exact ⟨a'', chartIndex4, y', e, hy', hChartCoordPrime, hInjLoc⟩
  · intro a ha D i
    rw [hOrbitFinite3.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact log_derivative_constraints_map Γ σ hσ a₀ (hRowDerivations τ a₀ ha₀) D i
  · intro O hO hValuation8 a ha
    exact hint O hO hValuation8 a (hOrbitSubset (hOrbitFinite3.mem_toFinset.1 ha))

end IntegralApproximationReduction

end ArithmeticResults.LogCotangent2
