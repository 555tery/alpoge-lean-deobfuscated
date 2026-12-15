/- Reading edition
Shows that translations from a divisible specialization stabilizer subgroup fix an
intermediate field characterized by the derivations preserving the image of the forms.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
open MvPolynomial ExactFormsToStableDerivations

variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem alg_hom_ext_of_map_generating_point {P : S.G.RationalPoint2 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) →
    K} (hHas : P.Has2 ξ)
    (hXiBase : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) hHas
  have h2 := S.G.map_has_coords S.homogeneous (g.restrictScalars S.k) hHas
  rw [hfg] at h1
  obtain ⟨u, -, huSpec⟩ := h2.exists_finite_approx_smul h1
  have hu1 : u = 1 := by simpa [hXiBase] using (congrFun huSpec o).symm
  have hCoord : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun huSpec i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, hCoord]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem exists_conjugate_derivation (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem form_value_eq_of_translation_aut {P : S.G.RationalPoint2 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) →
    K} (h : S.ω.InChart2 o ξ)
    (hHas : P.Has2 ξ) {b : S.G.RationalPoint2 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value2 a o ξ D' = τ (S.ω.value2 a o ξ D) := by
  have h1 := S.G.invariant_form_map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.log_derivative_const D' b) a
  change S.G.tripleForm S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.sum_term_eq_triple_form S.homogeneous a (D'.restrictScalars S.k) hHas h
  have e2 := S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hHas h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem translation_fixes_intermediate_field {P : S.G.RationalPoint2 K}
    (hP : S.Generates2 P) {S₀ : AddSubgroup (S.G.RationalPoint2 S.E)} (hSZero : S₀ ≤ S.specialisationStabilizer P)
        (hDivEq2 : isDivisibleSubgroup S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.InChart2 o ξ) (hHas : P.Has2 ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      PreservesFormImage (fun (D : Derivation S.E K K) a => S.ω.value2 a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.RationalPoint2 S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := ProductCompatibility.Generates2.adjoin_eq_top2 S hP hHas h.2.1
  obtain ⟨T, hT⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hP
  obtain ⟨m, e', σ, hBasisMem7, hBasisCoords, hBasisExpansion⟩ :=
    FieldDerivations.exists_coordinate_basis (LinearMap.range (logFormLinearMap (E := S.E) S.ω o ξ))
  have hInvariant14 : ∀ (b : S.specialisationStabilizer P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set packedVertexRule := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (logFormLinearMap (E := S.E) S.ω o ξ),
        (fun a => packedVertexRule (v a)) ∈ LinearMap.range (logFormLinearMap (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := exists_conjugate_derivation S packedVertexRule D
      exact ⟨D', funext fun a => form_value_eq_of_translation_aut S h hHas packedVertexRule (hT b) D D' hD' a⟩
    have h1 := hBasisExpansion _ (hV _ (hBasisMem7 s'))
    have h3 : ∀ t, packedVertexRule (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [hBasisCoords]
      split_ifs <;> simp
    have h4 : (∑ t, packedVertexRule (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have hRestrict10 : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      PreservesFormImage (fun (D : Derivation S.E K K) a => S.ω.value2 a o ξ D) D := by
    intro D hD u
    have hu := hBasisExpansion _ (LinearMap.mem_range_self (logFormLinearMap (E := S.E) S.ω o ξ) u)
    have hEst : (fun a => D (logFormLinearMap S.ω o ξ u a)) = ∑ t, D (logFormLinearMap S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hBasisMem7 t) :
      ∑ t, D (logFormLinearMap S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (logFormLinearMap (E := S.E) S.ω o ξ))
    exact ⟨s₁, hEst.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion hSZero)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have hStepConclusion : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact hInvariant14 (AddSubgroup.inclusion hSZero (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine FieldDerivations.isAlgebraic_of_derivations_zero fun D => ?_
    have hst := hRestrict10 (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, hStepConclusion s' a⟩
    exact (hN _).1 hst f hf
  have hRoot5 : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let tauMap : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply tauMap f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 hRoot5)
  set b₀ : S.specialisationStabilizer P := AddSubgroup.inclusion hSZero ⟨s, hs⟩
  have hTauLe5 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := alg_hom_ext_of_map_generating_point S hHas h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := hDivEq2.fixed_of_finite_orbit τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [hTauLe5]
  exact h0

end ArithmeticResults.LogCotangent2.IntegralSelfStepsReduction
