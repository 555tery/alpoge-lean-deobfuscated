/- Reading edition
Builds prime ideals of small-valuation elements in subalgebras of a model, proves
valuation facts for constants and germs, and derives the model compatibility input via
local reduction.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace model_compatibility_input_holds

open IsLocalRing

theorem exists_annihilator_outside_prime {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.FormallyUnramified k R] (Q : Ideal R) [Q.IsPrime] {x : R} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x = 0 := by
  have := Algebra.FormallyUnramified.finite_of_free k (Localization.AtPrime Q)
  have hF : IsField (Localization.AtPrime Q) :=
    have := IsArtinianRing.of_finite k (Localization.AtPrime Q)
    have := Algebra.FormallyUnramified.isReduced_of_field k (Localization.AtPrime Q)
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  have h0 : algebraMap R (Localization.AtPrime Q) x = 0 := by
    have hm : algebraMap R (Localization.AtPrime Q) x ∈
        maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [isField_iff_maximalIdeal_eq.mp hF] at hm
    simpa using hm
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp h0
  exact ⟨m, hm, hm'⟩

theorem exists_mul_mem_sup_maximalIdeal_map {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (J : Ideal B) [Algebra.FormallyUnramified O (B ⧸ J)]
    (Q : Ideal B) [Q.IsPrime] {x : B} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
  by_cases hI : J ⊔ (maximalIdeal O).map (algebraMap O B) ≤ Q
  · let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
    let S := B ⧸ J
    let R := S ⧸ (maximalIdeal O).map (algebraMap O S)
    let φ : B →+* R := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)
    have hφ : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hKer : ∀ y, φ y = 0 ↔ y ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
      intro y
      show Ideal.Quotient.mk _ (Ideal.Quotient.mk J y) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : (maximalIdeal O).map (algebraMap O S) =
          ((maximalIdeal O).map (algebraMap O B)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_map]; rfl
      rw [this, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    have hk : RingHom.ker φ ≤ Q := fun y hy => hI ((hKer y).mp hy)
    have : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hk
    have : Algebra.FiniteType O R := Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ O _).comp (Ideal.Quotient.mkₐ O J))
      ((Ideal.Quotient.mkₐ_surjective O _).comp (Ideal.Quotient.mkₐ_surjective O J))
    have : Algebra.FiniteType (O ⧸ maximalIdeal O) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType O _ R
    obtain ⟨t', ht', h0⟩ := exists_annihilator_outside_prime (k := O ⧸ maximalIdeal O) (Q.map φ)
      (Ideal.mem_map_of_mem φ hx)
    obtain ⟨t, rfl⟩ := hφ t'
    refine ⟨t, fun h => ht' (Ideal.mem_map_of_mem φ h), (hKer _).mp ?_⟩
    rw [map_mul, h0]
  · obtain ⟨t, hCoordMem11, hLocalAux4⟩ := Set.not_subset.mp hI
    exact ⟨t, hLocalAux4, Ideal.mul_mem_right x _ hCoordMem11⟩

theorem valuation_eq_one_of_mem_inv_mem6 {K : Type} [Field K] {P : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ P)
    (h2 : x⁻¹ ∈ P) : P.valuation x = 1 := by
  have a1 := (P.valuation_le_one_iff x).mpr h1
  have a2 := (P.valuation_le_one_iff x⁻¹).mpr h2
  refine le_antisymm a1 (not_lt.mp fun h => ?_)
  have e : P.valuation x * P.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h3 : P.valuation x * P.valuation x⁻¹ ≤ P.valuation x :=
    mul_le_of_le_one_right zero_le a2
  rw [e] at h3
  exact absurd h (not_lt.mpr h3)

theorem valuation_mul_lt_one7 {K : Type} [Field K] {P : ValuationSubring K} {x y : K} (hx : x ∈ P)
    (hy : P.valuation y < 1) : P.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((P.valuation_le_one_iff x).mpr hx)) hy

theorem valuation_algebraMap_nonzero_eq_one (M : ImportedModel) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0) :
    P.valuation (algebraMap M.O M.K e) = 1 := by
  have heBound2 : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  refine valuation_eq_one_of_mem_inv_mem6 ((map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr heBound2) (hP _) ?_
  rw [← map_inv₀]; exact hP _

def smallValuationIdeal {M : ImportedModel} (P : ValuationSubring M.K) (A : Subalgebra M.O M.K)
    (hAAux : (A : Set M.K) ⊆ P) : Ideal A where
  carrier := {x | P.valuation x.1 < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    show P.valuation (x.1 + y.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show P.valuation (c.1 * x.1) < 1
    exact valuation_mul_lt_one7 (hAAux c.2) hx

def pulledBackMaximalIdeal {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : IsComponentGerm Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) : Ideal B where
  carrier := {x | Q.valuation (Γ.ρ ⟨x.1, hA.le (hBA x.2)⟩) < 1}
  zero_mem' := by
    show Q.valuation (Γ.ρ 0) < 1
    simp
  add_mem' {x y} hx hy := by
    show Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ + ⟨y.1, hA.le (hBA y.2)⟩)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Q.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show Q.valuation (Γ.ρ (⟨c.1, hA.le (hBA c.2)⟩ * ⟨x.1, hA.le (hBA x.2)⟩)) < 1
    rw [map_mul]
    have : Γ.ρ ⟨c.1, hA.le (hBA c.2)⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]; exact ⟨_, hBA c.2, rfl⟩
    exact valuation_mul_lt_one7 this hx

theorem valuation_rho_le_one {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : IsComponentGerm Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Q.valuation (Γ.ρ f) ≤ 1 := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact (Q.valuation_le_one_iff _).mpr this

instance instIsPrimePulledBackMaximalIdeal {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) :
    (pulledBackMaximalIdeal hA B hBA).IsPrime where
  ne_top' h := by
    have : (1 : B) ∈ pulledBackMaximalIdeal hA B hBA := h ▸ Submodule.mem_top
    change Q.valuation (Γ.ρ 1) < 1 at this
    simp at this
  mem_or_mem' {x y} h := by
    change Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ * ⟨y.1, hA.le (hBA y.2)⟩)) < 1 at h
    rw [map_mul, map_mul] at h
    by_contra hc
    push Not at hc
    have hx := le_antisymm (valuation_rho_le_one hA _ (hBA x.2)) (not_lt.mp hc.1)
    have hy := le_antisymm (valuation_rho_le_one hA _ (hBA y.2)) (not_lt.mp hc.2)
    change Q.valuation (Γ.ρ ⟨x.1, _⟩) = 1 at hx
    change Q.valuation (Γ.ρ ⟨y.1, _⟩) = 1 at hy
    rw [hx, hy, one_mul] at h
    exact lt_irrefl _ h

theorem rho_mem_of_mem {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : IsComponentGerm Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Γ.ρ f ∈ Q := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact this

theorem mem_of_smul_mem (M : ImportedModel) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0)
    {x : M.K} (hx : e • x ∈ P) : x ∈ P := by
  have heBound2 : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  have h1 : (algebraMap M.O M.K e)⁻¹ ∈ P := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]; exact hP _
  have h2 : algebraMap M.O M.K e ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr heBound2
  have : x = (algebraMap M.O M.K e)⁻¹ * (e • x) := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [this]; exact P.mul_mem _ _ h1 hx

theorem exists_decomposition_of_valuation_lt_one (b : CurveArithmeticPrerequisites) {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.toImportedCharts) (hMemA : c.1 ≤ A)
    (hloc : ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1)
    (J : Ideal c.1) (hJPow : Algebra.FormallyUnramified M.O (c.1 ⧸ J)) {ϖ : M.O}
    (hm : maximalIdeal M.O = Ideal.span {ϖ}) (f : Γ.V) (hfA : f.1 ∈ A)
    (hf : Q.valuation (Γ.ρ f) < 1) :
    ∃ a ∈ A, ∃ u ∈ A, ∃ j ∈ J, f.1 = ϖ • a + u * (j : M.K) := by
  have hft : Algebra.FiniteType M.O c.1 :=
    (b.hExtrapolationInput M.O M.K c.1 c.2 (M.atlas.chart2 c hc)).2.2.1
  obtain ⟨s, hs, hs0, hInvMem2, hMulEvalBound⟩ := hloc f.1 hfA
  have hx : (⟨s * f.1, hMulEvalBound⟩ : c.1) ∈ pulledBackMaximalIdeal hA c.1 hMemA := by
    show Q.valuation (Γ.ρ ⟨s * f.1, hA.le (hMemA hMulEvalBound)⟩) < 1
    have : (⟨s * f.1, hA.le (hMemA hMulEvalBound)⟩ : Γ.V) = ⟨s, hA.le (hMemA hs)⟩ * f := rfl
    rw [this, map_mul]
    exact valuation_mul_lt_one7 (rho_mem_of_mem hA _ (hMemA hs)) hf
  obtain ⟨t, hLocalAux4, htx⟩ := exists_mul_mem_sup_maximalIdeal_map (O := M.O) J (pulledBackMaximalIdeal hA c.1 hMemA) hx
  rw [hm, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at htx
  obtain ⟨y, hy, z, hz, hyz⟩ := htx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have htLower : Q.valuation (Γ.ρ ⟨t.1, hA.le (hMemA t.2)⟩) = 1 :=
    le_antisymm (valuation_rho_le_one hA _ (hMemA t.2)) (not_lt.mp hLocalAux4)
  have hInvPow2 : t.1⁻¹ ∈ A := hA.unit _ (hMemA t.2) htLower
  have hPos12 : t.1 ≠ 0 := by
    intro h
    have : (⟨t.1, hA.le (hMemA t.2)⟩ : Γ.V) = 0 := Subtype.ext h
    rw [this, map_zero, map_zero] at htLower
    exact zero_ne_one htLower
  refine ⟨(t.1⁻¹ * s⁻¹) * a.1, A.mul_mem (A.mul_mem hInvPow2 hInvMem2) (hMemA a.2), t.1⁻¹ * s⁻¹,
    A.mul_mem hInvPow2 hInvMem2, y, hy, ?_⟩
  have e := congrArg Subtype.val hyz
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at e
  rw [Algebra.smul_def]
  field_simp
  linear_combination -e

theorem markedGerm_holds (b : CurveArithmeticPrerequisites) : MarkedGermUniquenessAndLifting := by
  intro M Γ Q A T hA hT hTop2 P hP hAAux
  obtain ⟨c, hc, hMemA, hloc⟩ := hA.chart2
  obtain ⟨J, hIndexJ, hJPow⟩ := hT c hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hVarpiPos : ϖ ≠ 0 := hϖ.ne_zero
  have hJP : ∀ P' ∈ T, (A : Set M.K) ⊆ P' → ∀ j ∈ J, P'.valuation (j : M.K) < 1 :=
    fun P' hP' hPPrimeAux2 j hj => hIndexJ j hj P' hP' (fun x hx => hPPrimeAux2 (hMemA hx))
  have hKappaSqEq : ∀ P₁ ∈ T, ∀ hPFirstAux : (A : Set M.K) ⊆ P₁,
      smallValuationIdeal P₁ A hPFirstAux ≤ J.map (Subalgebra.inclusion hMemA) := by
    intro P₁ hP₁ hPFirstAux
    have hNoetherian : IsNoetherianRing A := hA.noetherian
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span {algebraMap M.O A ϖ}) (IsNoetherian.noetherian _) ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
      intro y
      set z : A := algebraMap M.O A ϖ * y + 1
      have hz : (⟨z.1, hA.le z.2⟩ : Γ.V) = ⟨algebraMap M.O M.K ϖ, Γ.base ϖ⟩ *
          ⟨y.1, hA.le y.2⟩ + 1 := rfl
      have hres : residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).mpr (hm ▸ Ideal.mem_span_singleton_self ϖ)
      have hρ : Γ.ρ ⟨z.1, hA.le z.2⟩ = 1 := by
        rw [hz, map_add, map_mul, Γ.const, hres, map_zero, zero_mul, zero_add, map_one]
      have hWitness : Q.valuation (Γ.ρ ⟨z.1, hA.le z.2⟩) = 1 := by rw [hρ, map_one]
      have hinv : z.1⁻¹ ∈ A := hA.unit _ z.2 hWitness
      have hZero : z.1 ≠ 0 := by
        intro h
        have : (⟨z.1, hA.le z.2⟩ : Γ.V) = 0 := Subtype.ext h
        rw [this, map_zero] at hρ
        exact zero_ne_one hρ
      exact (Units.mkOfMulEqOne z ⟨z.1⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hZero))).isUnit
    · intro x hx
      have hx' : P₁.valuation x.1 < 1 := hx
      have hxQ : Q.valuation (Γ.ρ ⟨x.1, hA.le x.2⟩) < 1 := by
        refine lt_of_le_of_ne (valuation_rho_le_one hA _ x.2) fun h1 => ?_
        have hinv : x.1⁻¹ ∈ A := hA.unit _ x.2 h1
        have hx0 : x.1 ≠ 0 := by
          intro h
          have : (⟨x.1, hA.le x.2⟩ : Γ.V) = 0 := Subtype.ext h
          rw [this, map_zero, map_zero] at h1
          exact zero_ne_one h1
        rw [valuation_eq_one_of_mem_inv_mem6 hx0 (hPFirstAux x.2) (hPFirstAux hinv)] at hx'
        exact lt_irrefl _ hx'
      obtain ⟨a, ha, u, hu, j, hj, he⟩ :=
        exists_decomposition_of_valuation_lt_one b hA hc hMemA hloc J hJPow hm ⟨x.1, hA.le x.2⟩ x.2 hxQ
      have hva : P₁.valuation a < 1 := by
        have h1 : ϖ • a = x.1 - u * (j : M.K) := by
          change x.1 = _ at he
          rw [he, add_sub_cancel_right]
        have h2 : P₁.valuation (ϖ • a) < 1 := by
          rw [h1]
          exact lt_of_le_of_lt (P₁.valuation.map_sub _ _)
            (max_lt hx' (valuation_mul_lt_one7 (hPFirstAux hu) (hJP P₁ hP₁ hPFirstAux j hj)))
        rwa [Algebra.smul_def, map_mul, valuation_algebraMap_nonzero_eq_one M (hTop2 P₁ hP₁).1 hVarpiPos, one_mul] at h2
      have hxe : x = (⟨u, hu⟩ : A) * Subalgebra.inclusion hMemA j +
          algebraMap M.O A ϖ • (⟨a, ha⟩ : A) := by
        apply Subtype.ext
        change x.1 = _ at he
        rw [he]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, smul_eq_mul, Subalgebra.coe_algebraMap,
          Subalgebra.coe_inclusion, Algebra.smul_def]
        ring
      rw [hxe]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj))
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
          (show P₁.valuation a < 1 from hva))
  have hAgreement : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ →
      ∀ x ∈ A, P₁.valuation x < 1 → P₂.valuation x < 1 := by
    intro P₁ hP₁ hPFirstAux P₂ hP₂ hPSecondAux x hx hx1
    have h := hKappaSqEq P₁ hP₁ hPFirstAux (show (⟨x, hx⟩ : A) ∈ smallValuationIdeal P₁ A hPFirstAux from hx1)
    have hle : J.map (Subalgebra.inclusion hMemA) ≤ smallValuationIdeal P₂ A hPSecondAux :=
      Ideal.map_le_iff_le_comap.mpr fun j hj => hJP P₂ hP₂ hPSecondAux j hj
    exact hle h
  have hle : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ → P₁ ≤ P₂ := by
    intro P₁ hP₁ hPFirstAux P₂ hP₂ hPSecondAux f hf
    obtain ⟨hCover3, -, hAF⟩ := b.hGenerated11 M c hc
    have hsub : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P₁ := by
      intro x hx
      obtain ⟨e, he0, hex⟩ := (hAF x).mp hx
      exact mem_of_smul_mem M (hTop2 P₁ hP₁).1 he0 (hPFirstAux (hMemA hex))
    obtain ⟨s, hs, hs1, hMulEvalBound⟩ := ((b.hNormalize4 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring
      hCover3.isDedekind hCover3.fraction).2.2 P₁ hsub).1 f hf
    obtain ⟨e, he0, exists_integer_log_deriv_relation⟩ := (hAF s).mp hs
    obtain ⟨e', heSpec3, hImageMem19⟩ := (hAF (s * f)).mp hMulEvalBound
    have hu : e' • e • s ∈ c.1 := c.1.smul_mem exists_integer_log_deriv_relation e'
    have hw : e • e' • (s * f) ∈ c.1 := c.1.smul_mem hImageMem19 e
    have hu1 : P₁.valuation (e' • e • s) = 1 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, valuation_algebraMap_nonzero_eq_one M (hTop2 P₁ hP₁).1 heSpec3,
        valuation_algebraMap_nonzero_eq_one M (hTop2 P₁ hP₁).1 he0, hs1, one_mul, one_mul]
    have hu2 : P₂.valuation (e' • e • s) = 1 := by
      refine le_antisymm ((P₂.valuation_le_one_iff _).mpr (hPSecondAux (hMemA hu))) (not_lt.mp fun h => ?_)
      have := hAgreement P₂ hP₂ hPSecondAux P₁ hP₁ hPFirstAux _ (hMemA hu) h
      rw [hu1] at this
      exact lt_irrefl _ this
    have hu0 : e' • e • s ≠ 0 := by
      intro h; rw [h, map_zero] at hu2; exact zero_ne_one hu2
    have hinv : (e' • e • s)⁻¹ ∈ P₂ := by
      refine (P₂.valuation_le_one_iff _).mp ?_
      rw [map_inv₀, hu2, inv_one]
    have hfe : f = (e • e' • (s * f)) * (e' • e • s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu0]
      simp only [Algebra.smul_def]
      ring
    rw [hfe]
    exact P₂.mul_mem _ _ (hPSecondAux (hMemA hw)) hinv
  refine ⟨fun P' hP' hPPrimeAux2 => le_antisymm (hle P' hP' hPPrimeAux2 P hP hAAux) (hle P hP hAAux P' hP' hPPrimeAux2),
    ?_⟩
  intro f hfA hf
  obtain ⟨a, ha, u, hu, j, hj, he⟩ := exists_decomposition_of_valuation_lt_one b hA hc hMemA hloc J hJPow hm f hfA hf
  refine ⟨ϖ, hm ▸ Ideal.mem_span_singleton_self ϖ, a, ha, ?_⟩
  rw [he, add_sub_cancel_left]
  exact valuation_mul_lt_one7 (hAAux hu) (hJP P hP hAAux j hj)

end model_compatibility_input_holds

theorem model_compatibility_input_holds : ModelCompatibilityInput := by
  intro b
  exact model_compatibility_input_holds.markedGerm_holds b

end ArithmeticCore.SmoothCurveData
