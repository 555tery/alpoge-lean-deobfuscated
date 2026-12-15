/- Reading edition
Defines étale atlases and local rings for smooth curve models and formulates conditions
relating valuations, divisor degrees, differentials, genus, and good reduction.
-/

import P.Curves.F.FunctionFieldValuationsAndGenusCriteria

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def IsAffineChart (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure IsEtaleAtlas (𝒜 : Set (Subalgebra R K × K)) : Prop where
  chart2 : ∀ c ∈ 𝒜, IsAffineChart c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def InvClosedOnUnits (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def GeneratesPoleIdeal (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure ImportedModel : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [exists_section_attaining_component_bound : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [instAlgebra6 : Algebra O K]
  [expTower : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [perfectField2 : PerfectField F]
  [fieldProperty : PerfectField (ResidueField O)]
  function : IsFunctionField2 F K
  toImportedCharts : Set (Subalgebra O K × K)
  atlas : IsEtaleAtlas toImportedCharts

attribute [instance] ImportedModel.ring ImportedModel.domain ImportedModel.discrete ImportedModel.small ImportedModel.exists_section_attaining_component_bound ImportedModel.algebra₁ ImportedModel.algebra₂
  ImportedModel.instAlgebra6 ImportedModel.expTower ImportedModel.fraction ImportedModel.perfectField2 ImportedModel.fieldProperty

abbrev ImportedModel.residueField4 (M : ImportedModel) : Type := ResidueField M.O

structure RelativeHeightBounds (M : ImportedModel) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.residueField4 L]
  ρ : V →+* L
  surjective_to_field : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.residueField4 L (residue M.O a)
  generic2 : ∃ c ∈ M.toImportedCharts, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.residueField4 (ρ z)

attribute [instance] RelativeHeightBounds.field RelativeHeightBounds.algebra

structure IsComponentGerm {M : ImportedModel} (Γ : RelativeHeightBounds M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.residueField4 Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  saturated : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  chart2 : ∃ c ∈ M.toImportedCharts, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def VanishesAtPoles {M : ImportedModel} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure LocalGermData {M : ImportedModel} (Γ : RelativeHeightBounds M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.residueField4 Q → IsComponentGerm Γ Q (A Q) ∧ GeneratesPoleIdeal ψ (A Q) (t Q).1
  divisor : IsLocalParameterChoice M.residueField4 (fun Q => Γ.ρ (t Q)) S

def ChartRingProperties : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), IsAffineChart B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def EtaleImageProperties : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    IsAffineDedekindModel χ.range ∧ IsSeparatingTranscendental k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def EtaleCoordinateDerivation : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def DvrCompletionExists : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def ForDvrFractionFields (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def Bounded2 : Prop := ForDvrFractionFields fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def ChineseRemainderApprox : Prop := ForDvrFractionFields fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def Generate2 : Prop := ForDvrFractionFields fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def Estimates8 : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def GenericFiberChartProperties : Prop := ∀ M : ImportedModel, ∀ c ∈ M.toImportedCharts, IsAffineDedekindModel (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  IsSeparatingTranscendental M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def RelativeHeightBoundsExist : Prop := ∀ M : ImportedModel, Nonempty (RelativeHeightBounds M)

def ModelValuationProperties : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M), IsDiscreteValuationRing Γ.V ∧ IsOneVariableFunctionField M.residueField4 Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.toImportedCharts, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.residueField4 (Γ.ρ z)

def ComponentChartReduction : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M), ∀ c ∈ M.toImportedCharts, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.residueField4 Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ IsAffineDedekindModel B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def ComponentGermExistence : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (Q : ValuationSubring Γ.L), Over M.residueField4 Q → ∃ A, IsComponentGerm Γ Q A

def ComponentGermUniqueness : Prop := ∀ (M : ImportedModel) (Γ Γ' : RelativeHeightBounds M) Q Q' A A', IsComponentGerm Γ Q A → IsComponentGerm Γ' Q' A' →
  (∀ W, InvClosedOnUnits W (A : Set M.K) → InvClosedOnUnits W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def LocalPoleEquationProperties : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) Q A (ψ : M.K), IsComponentGerm Γ Q A → Transcendental M.F ψ →
  (∃ t, GeneratesPoleIdeal ψ A t) ∧ ∀ t, GeneratesPoleIdeal ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ polePowerSpace M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → InvClosedOnUnits W (A : Set M.K)

def ForDistinctComponentGerms (P : ∀ (M : ImportedModel) (ι : Type) [Fintype ι] (Γ : ι → RelativeHeightBounds M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : ImportedModel) (ι : Type) [Fintype ι] (Γ : ι → RelativeHeightBounds M) Q A ψ,
  (∀ i, IsComponentGerm (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def PoleApproximation : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) Q A (ψ : M.K), IsComponentGerm Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ integralClosureAdjoin M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, VanishesAtPoles ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ integralClosureAdjoin M.F ψ⁻¹, VanishesAtPoles ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def Assembly : Prop := ∀ (M : ImportedModel) (Γ Γ' : RelativeHeightBounds M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : integralClosureAdjoin M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), IsComponentGerm Γ Q A → IsComponentGerm Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, VanishesAtPoles ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', VanishesAtPoles ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def SimultaneousPoleApproximation : Prop := ForDistinctComponentGerms fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ integralClosureAdjoin M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, VanishesAtPoles ψ (A i) (b - a i - a')

def LocalFinrankBound : Prop := ForDistinctComponentGerms fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, GeneratesPoleIdeal ψ (A i) (t i).1) →
  ∑ i, valuationQuotientDimension M.residueField4 (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def SectionLatticeExistence : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def ReductionPreservesDimension : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.residueField4 Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.residueField4 E' = finrank M.F E

def ReducedPoleDivisorExistence : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (ψ : M.K), Transcendental M.F ψ → Nonempty (LocalGermData Γ ψ)

def ReducedDivisorDegreeAndPoleBounds : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (ψ : M.K) (Z : LocalGermData Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ polePowerSpace M.F ψ m → Γ.ρ f ∈ weightedPoleSpace M.residueField4 (fun Q => Γ.ρ (Z.t Q)) m

def ComponentValuationUniqueness : Prop := ∀ (M : ImportedModel) (Γ Γ' : RelativeHeightBounds M), Γ.V = Γ'.V

def UnramifiedSimpleExtension : Prop := ForDvrFractionFields fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def AtlasAdjoinRootBaseChange : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → IsEtaleAtlas 𝒜 → IsEtaleAtlas ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def ModelAdjoinRootBaseChange : Prop := ∀ (M : ImportedModel) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : ImportedModel)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.toImportedCharts,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.toImportedCharts

def UniqueValuationAboveComponent : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def ComponentFunctionField : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M), IsFunctionField2 M.residueField4 Γ.L

def ChartDerivationReduction : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (z : Γ.V), ∀ c ∈ M.toImportedCharts, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.residueField4 Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.residueField4 Γ.L (Γ.ρ f) = Γ.ρ f' • D M.residueField4 Γ.L (Γ.ρ z)

def RegularDifferentialReduction : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ regularFormsAtAllValuationRings M.F M.K → Γ.ρ s • D M.residueField4 Γ.L (Γ.ρ z) ∈ regularFormsAtAllValuationRings M.residueField4 Γ.L

def GenusLeResidueGenus : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) g g', HasRiemannRochGenus M.F M.K g → HasRiemannRochGenus M.residueField4 Γ.L g' → g ≤ g'

def ReductionPreservesGenus : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) g, HasRiemannRochGenus M.F M.K g → HasRiemannRochGenus M.residueField4 Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.residueField4 (Γ.ρ φ) ∧ finrank M.residueField4⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def FinitePlaceValuationMembership : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def GoodReductionCriterion2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (IsEtaleAtlas 𝒜 → HasRiemannRochGenus F K g → HasGoodGenusReduction K g w.1)

def SmoothClosuresOfGoodReduction : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → HasRiemannRochGenus F K g →
  HasGoodGenusReduction K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (integralClosureAdjoin O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end ArithmeticCore.SmoothCurveData
