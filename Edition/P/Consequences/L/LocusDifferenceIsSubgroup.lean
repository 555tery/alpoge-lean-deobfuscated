/- Reading edition
Combines linear algebra on log form relations, transfer under field maps and
specialisation restriction to show the locus of a point minus a constant field
specialisation is a subgroup inside the stabilizer.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.S.SpecialisationDifferencesInStabilizer
public import P.Consequences.D.DerivationExtensionAndCompatibleSteps

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

private theorem isAlgClosed_of_range_algebraic {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem exists_lin_comb_of_kernel {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (alpha2 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, alpha2 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, alpha2 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, alpha2 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, alpha2 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v hWitness => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at hWitness
    rw [LinearMap.mem_ker, hK]
    exact h v hWitness
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem log_derivative_sub (D : Derivation S.E K K) (A B : S.G.RationalPoint2 K) :
    S.logDerivative D (A - B) = S.logDerivative D A - S.logDerivative D B := by
  funext a
  simp [ProductCompatibility.logDerivative, map_sub]

private theorem usesStepsOf_of_relations {p : ℕ} {P : S.G.RationalPoint2 K} {δ : S.G.RationalPoint2 L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.logDerivative D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.logDerivative D δ b = 0) : S.UsesStepsOf P δ := by
  intro alpha2 hLamEq D
  obtain ⟨c, hcb⟩ := exists_lin_comb_of_kernel lam alpha2 fun v hWitness => hLamEq v ((hc v).1 hWitness)
  calc ∑ b, alpha2 b • S.logDerivative D δ b = ∑ b, ∑ i, c i • (lam i b • S.logDerivative D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.logDerivative D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem usesStepsOf_map_iff {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.RationalPoint2 K₀) (δ : S.G.RationalPoint2 L) :
    S.UsesStepsOf (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.UsesStepsOf P₀ δ := by
  simp only [ProductCompatibility.UsesStepsOf, S.exists_derivation_map_iff]

private theorem stabilizer_map_eq {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.RationalPoint2 K₀) :
    S.specialisationStabilizer (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.specialisationStabilizer P₀ := by
  rw [ProductCompatibility.specialisationStabilizer, ProductCompatibility.specialisationStabilizer, S.locus_map_eq]

private theorem specialises_restrict_scalars {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 C p) :
    P.Specialises2 S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem zero_mem_locus_of_specialises_zero {P : S.G.RationalPoint2 K} (h : P.Specialises2 S.E (0 : S.G.RationalPoint2 L)) :
    (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations P := by
  have h0 : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations (0 : S.G.RationalPoint2 L) := by
    have := S.locus_map_eq (Algebra.ofId S.E L) (0 : S.G.RationalPoint2 S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact importedLogForms.RationalPoint2.Specialises2.trans h h0

private theorem logForm_relation_map {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.RationalPoint2 K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.logDerivative D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.logDerivative D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  have hfo : S.ω.InChart2 o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, ho.2.2 j, map_zero]⟩
  have hWitness : ∀ (D : Derivation S.E K K) b, S.logDerivative D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous b _ hx ho]
    simp [importedLogForms.value2]
  have hv' : ∀ b, S.logDerivative D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous b _ (S.G.map_has_coords S.homogeneous _ hx) hfo]
    simp only [importedLogForms.value2, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [hWitness, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have hSpecAux : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, hSpecAux, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem DifferentialBasisData.locus_sub_eq_subgroup (hsub : DifferencesInStabilizerOfSteps) (haLe4 : UsesStepsOfStabilizerClosure) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.DifferentialBasisData g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.logDerivative D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.RationalPoint2 C} {η : Fin (S.r + 1) → C} (hη : S.ω.InChart2 o η) (hQ : Q.Has2 η)
    (hspec : SpecializesPolynomialRelations C ξ η) :
    ∃ H : AddSubgroup (S.G.RationalPoint2 S.E),
      S.specialisations (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.specialisationStabilizer P := by
  classical
  set qMap := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - qMap with hδ
  haveI : IsAlgClosed C := isAlgClosed_of_range_algebraic _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_generating_model P
  have hstab : S.specialisationStabilizer P = S.specialisationStabilizer P₀ := by rw [← hP₀]; exact S.stabilizer_map_eq _ _
  have hTarget5 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.RationalPoint2 L), S.UsesStepsOf P δ' ↔ S.UsesStepsOf P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.usesStepsOf_map_iff _ _ _
  have hPQ : P.Specialises2 C qMap := by
    refine (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval Γ.has_transfer (S.G.map_has_coords S.homogeneous _ hQ) Γ.inChart.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have hP4 : P.Specialises2 C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with hDiffPos
  have hUsesStepsPrime : S.UsesStepsOf P δ' := by
    refine S.usesStepsOf_of_relations Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.logForm_relation_map (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.logForm_relation_map (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [hDiffPos, log_derivative_sub]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have hDeltaPrimeNonneg : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations δ' := by
    have := S.G.specialises_sub_map S.homogeneous i i' hi hP4 hP4
    rw [sub_self] at this
    exact S.zero_mem_locus_of_specialises_zero (S.specialises_restrict_scalars this)
  have hRhoControl : δ'.Specialises2 S.E δ := S.specialises_restrict_scalars (S.G.specialises_sub_map S.homogeneous i i' hi hP4 hPQ)
  have hLocalMax : S.specialisations δ' ⊆ S.specialisationStabilizer P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((hTarget5 δ').1 hUsesStepsPrime) c hc 0 hDeltaPrimeNonneg
    rwa [sub_zero, ← hstab] at this
  have hClosed4 : S.zariskiDominated (S.specialisationStabilizer P) δ := by
    have := (S.locus_vanishing_iff_specialises δ' δ).2 hRhoControl
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (hLocalMax hp)
  have hUsesSteps2 : S.UsesStepsOf P δ := (hTarget5 δ).2 (haLe4 S K₀ Ω P₀ δ hgen (hstab ▸ hClosed4))
  have hZeroMemFamily : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have hQLe3 : Q.Specialises2 C qMap := DifferencesInStabilizerOfSteps.specialises_map_base_change S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.specialises_sub_map S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ hQLe3
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (importedLogForms.RationalPoint2.has_rep P)) (importedLogForms.RationalPoint2.has_rep P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = qMap := rfl
    rw [e1, e2, sub_self] at this
    exact S.zero_mem_locus_of_specialises_zero (S.specialises_restrict_scalars this)
  have hFamilySubsetStabilizer : S.specialisations δ ⊆ S.specialisationStabilizer P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((hTarget5 δ).1 hUsesSteps2) c hc 0 hZeroMemFamily
    rwa [sub_zero, ← hstab] at this
  have hUsesStepsSelf : S.UsesStepsOf δ δ := by
    intro alpha2 hLamEq D
    refine hUsesSteps2 alpha2 (fun v hWitness => hLamEq v ?_) D
    obtain ⟨D₀, hDAux⟩ := hWitness
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [hDAux]
      have := ((Γ.constant v).2 ⟨D₀, hDAux⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      FieldDerivations.derivation_zero_of_algebraic_adjoin (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have hQNonneg : S.logDerivative D₀ qMap = 0 := by
      funext a
      have := S.G.invariant_form_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [ProductCompatibility.logDerivative, Pi.zero_apply]
      rw [this]
      have hZeroAux := congrFun (UsesStepsOfStabilizerClosure.log_derivative_zero_derivation S Q) a
      simp only [ProductCompatibility.logDerivative, Pi.zero_apply] at hZeroAux
      rw [hZeroAux, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, log_derivative_sub, hDAux, hQNonneg, sub_zero]
  obtain ⟨K₁, δ₀, hGenusB, hδ₀⟩ := S.exists_generating_model δ
  have hSubset22 : ∀ c ∈ S.specialisations δ, c ∈ S.specialisationStabilizer δ := fun c hc => by
    have hA : S.UsesStepsOf δ₀ δ := (S.usesStepsOf_map_iff K₁.val δ₀ δ).1 (by rw [hδ₀]; exact hUsesStepsSelf)
    have := hsub S K₁ Ω δ₀ δ hGenusB hA c hc 0 hZeroMemFamily
    rwa [sub_zero, ← S.stabilizer_map_eq K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.specialisationStabilizer δ → c ∈ S.specialisations δ := fun c hc => by
    have := (S.mem_stabilizer_iff2 δ c).1 hc 0 hZeroMemFamily
    rwa [zero_add] at this
  exact ⟨S.specialisationStabilizer δ, Set.ext fun c => ⟨hSubset22 c, hmem c⟩, fun c hc => hFamilySubsetStabilizer (hmem c hc)⟩

end ArithmeticResults.LogCotangent2.ProductCompatibility
