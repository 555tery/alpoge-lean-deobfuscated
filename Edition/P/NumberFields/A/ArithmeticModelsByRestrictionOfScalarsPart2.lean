/- Reading edition
Combines restriction of scalars, Witt reduction properties, and local defect identities to
construct arithmetic models equipped with compatible degree theories.
-/

import P.NumberFields.A.ArithmeticModelsAndDegreeAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

def restrictScalarsMatrix {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrixTensorIdentity {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure TensorIdentityEquivalence (T T' : Closed2) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrixTensorIdentity n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap2 t) = (e κ S).comap2 (matrixTensorIdentity n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  scale2 : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale2 t S) = T.scale2 t (e ι S)

def ClosedSystemPowerExistence : Prop := ∀ (T : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : Closed2, Nonempty (TensorIdentityEquivalence T T' n)

def PowerActionLift : Prop := ∀ (T T' : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : TensorIdentityEquivalence T T' n)
  (a : T.GroupAction2 (finiteRenamingGroup CoordSlot)), ∃ a' : T'.GroupAction2 (finiteRenamingGroup CoordSlot), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure RestrictionOfScalars {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FiniteRankModel.{0} ℚ)
    (N : FiniteRankModel.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  size2 : ∀ {ι} [Fintype ι] (S : N.Sub ι), FiniteRankModel.size2 (e ι S) = Fintype.card n * FiniteRankModel.size2 S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (restrictScalarsMatrix b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap2 t) = (e κ S).comap2 (restrictScalarsMatrix b t)
  jet_block_map_eq_top : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def ScalarExtensionExistence : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FiniteRankModel.{0} ℚ), ∃ N : FiniteRankModel.{0} 𝔽, Nonempty (RestrictionOfScalars b M N)

structure EquivariantScalarExtension (A : EquivariantModel ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : EquivariantModel 𝔽
  st : RestrictionOfScalars b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  st_ext : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SubmoduleModel.Sub.stack fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def EquivariantScalarExtensionExistence : Prop := ScalarExtensionExistence → ∀ (A : EquivariantModel ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (EquivariantScalarExtension A 𝔽 ω)

section AuxiliaryParameterEstimates
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω)

def EquivariantScalarExtension.GeneratedCompatibilityAndDensity : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.Generated S → A.Generated (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.Generated U → E.B.Generated (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.Generated S' ∧ ValuedLattice.dist2 S S' < ε

def EquivariantScalarExtension.ScalarLocalDefectFormula (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localMapDefect ℓ (restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FiniteRankModel.size2 S)

def residueBasisMatrix (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (algClosureZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.upper_companion (ω i.2) else 0

def EquivariantScalarExtension.reduce2 (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (residueBasisMatrix ω π ι)

def EquivariantScalarExtension.ReductionPreservesDimension2 : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FiniteRankModel.size2 (M := (A.res π.1).M) (E.reduce2 π S) = FiniteRankModel.size2 S

def EquivariantScalarExtension.ReductionCompatibility : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.reduce2 π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.reduce2 π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.reduce2 π (S.blockSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.reduce2 π S).blockSum (E.reduce2 π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.reduce2 π S).map (t.map π.upper_companion) ≤ E.reduce2 π (S.map (toFieldMatrix t))) ∧
  ∀ U, E.reduce2 π (E.ext Unit U) = A.red π.1 U

def EquivariantScalarExtension.ReductionDefectSumBound : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* ResidueClosureWittVectors P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.reduce2 ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t))) ((E.reduce2 ⟨P, τ⟩ S).map (intMatrixCast _ t)) ≤
      A.localMapDefect P (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end AuxiliaryParameterEstimates

def ForAllScalarExtensions (Q : ∀ {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    EquivariantScalarExtension A.toEquivariantModel 𝔽 ω → Prop) : Prop :=
  ∀ (A : ArithmeticModel) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω), Q E

def LogNormCharacterization : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * logHouse a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * integerLogHeight q) → ∀ a, a ≠ 0 → χ a = c * logNorm2 a

def WittResidueKernelAndUniqueness : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.upper_companion ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* ResidueClosureWittVectors P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def WittLiftOfUnramifiedResidue : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algClosureZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P, Pair.upper_companion ⟨P, τ⟩ = ψ

def WittCountBoundsFromLifting : Prop := WittResidueKernelAndUniqueness → WittLiftOfUnramifiedResidue → WittHomCountBounds
def GeneratedExtensionAndDensity : Prop := ForAllScalarExtensions fun E => E.GeneratedCompatibilityAndDensity
def GeneratedScalarDefectFromLogNorm : Prop := LogNormCharacterization → GeneratedExtensionAndDensity → ForAllScalarExtensions fun E => E.ScalarLocalDefectFormula fun _ _ S => E.B.Generated S
def ScalarDefectExtensionByDensity : Prop := GeneratedExtensionAndDensity → (ForAllScalarExtensions fun E => E.ScalarLocalDefectFormula fun _ _ S => E.B.Generated S) →
  ForAllScalarExtensions fun E => E.ScalarLocalDefectFormula fun _ _ _ => True
def ReductionDimensionFromScalarDefect : Prop := WittResidueKernelAndUniqueness → (ForAllScalarExtensions fun E => E.ScalarLocalDefectFormula fun _ _ _ => True) →
  ForAllScalarExtensions fun {A} _ _ _ _ E => FrobeniusInvariantImageDimension A → E.ReductionPreservesDimension2
def ScalarExtensionReductionCompatibility : Prop := ForAllScalarExtensions fun E => E.ReductionCompatibility
def ReductionDefectBoundFromWittResidues : Prop := WittResidueKernelAndUniqueness → ForAllScalarExtensions fun E => E.ReductionDefectSumBound

structure ArithmeticRestrictionOfScalars {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : ArithmeticModel2 A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : RestrictionOfScalars b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.Generated S → A.Generated (st.e ι S)
  st_ext : ∀ U, st.e Unit (B.ext U) = SubmoduleModel.Sub.stack fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.localMapDefect ℓ t S = A.localMapDefect ℓ (matrixTensorIdentity (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def ArithmeticModelFromScalarExtension : Prop := ClosedSystemPowerExistence → PowerActionLift → ForAllScalarExtensions fun {A} {𝔽} _ _ {ω} E => E.GeneratedCompatibilityAndDensity →
  (E.ScalarLocalDefectFormula fun _ _ _ => True) → E.ReductionPreservesDimension2 → E.ReductionCompatibility → E.ReductionDefectSumBound →
  ∃ B : ArithmeticModel2 A 𝔽, Nonempty (ArithmeticRestrictionOfScalars (ω := ω) B)

def DegreeTheoryFromScalarRestriction : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : ArithmeticModel2 A 𝔽), IntegralBasisBounds 𝔽 ω → ArithmeticRestrictionOfScalars (ω := ω) B →
  Nonempty (ArithmeticDegreeTheory d B)

theorem arithmetic_model_with_degree_exists (basis : boundedIntegralBasisExistence) (power : ClosedSystemPowerExistence) (act : PowerActionLift) (bounded_images_form_sublattice : ScalarExtensionExistence)
    (scaledPartitionFamily : EquivariantScalarExtensionExistence) (char : LogNormCharacterization) (prime : WittResidueKernelAndUniqueness) (cmFieldPropertiesProof : GeneratedExtensionAndDensity) (swapLabel : GeneratedScalarDefectFromLogNorm)
    (toRatSubalgebra : ScalarDefectExtensionByDensity) (progression2 : ReductionDimensionFromScalarDefect) (rw : ScalarExtensionReductionCompatibility) (project2 : ReductionDefectBoundFromWittResidues) (arith : ArithmeticModelFromScalarExtension)
    (degree : DegreeTheoryFromScalarRestriction) : ArithmeticModelWithDegreeExistence := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := scaledPartitionFamily bounded_images_form_sublattice A.toEquivariantModel 𝔽 ω
  have all := toRatSubalgebra cmFieldPropertiesProof (swapLabel char cmFieldPropertiesProof)
  obtain ⟨B, ⟨hBSpec⟩⟩ := arith power act A 𝔽 ω E (cmFieldPropertiesProof A 𝔽 ω E) (all A 𝔽 ω E) (progression2 prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (project2 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good hBSpec⟩

end ArithmeticCore.NumberFields
