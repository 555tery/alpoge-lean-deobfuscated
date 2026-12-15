/- Reading edition
Packages a curve over a number field with good reduction away from a finite set of places,
defines integral spanning families and a lattice-pair condition, and states a
height-controlled lattice existence property.
-/

module
public import P.Arithmetic.E.EffectivePlaneModelHeightStatement
public import P.Arithmetic.L.LocalIntegralSpanAndBasisBounds
public import P.Arithmetic.I.IntegralPluricanonicalSectionReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain Module coordinateData.V FunctionFields

structure GoodReductionWithPrimitiveCoord {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  derivationConstants : Type
  functionField3 : Type
  [heightThreshold3 : Field derivationConstants]
  [functionFieldInst : Field functionField3]
  [algebra : Algebra derivationConstants functionField3]
  [isAlgClosed : IsAlgClosed derivationConstants]
  [fn : hasGraphSizeBound derivationConstants functionField3]
  reduction : FrobeniusPointReduction k L derivationConstants functionField3
  liesOver : reduction.LiesOverFinitePlace l
  good : reduction.IsGoodReductionOver K
  coord : K
  isPrimitive : reduction.IsSeparatingReduction (algebraMap K L coord)

attribute [instance] GoodReductionWithPrimitiveCoord.heightThreshold3 GoodReductionWithPrimitiveCoord.functionFieldInst GoodReductionWithPrimitiveCoord.algebra GoodReductionWithPrimitiveCoord.isAlgClosed GoodReductionWithPrimitiveCoord.fn

def GoodReductionWithPrimitiveCoord.levelLattice {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : GoodReductionWithPrimitiveCoord K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.IsIntegralSection F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure Datum3 (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [fieldInst3 : Field F]
  [numberField : NumberField F]
  [importedKappa3 : Field K]
  [extensionFieldInst : Field L]
  [algebraInst : Algebra F K]
  [towerInst : Algebra F L]
  [algebraKL : Algebra K L]
  [algebraClosureL : Algebra (AlgebraicClosure F) L]
  [towerFKL : IsScalarTower F K L]
  [towerFClosureL : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : hasGraphSizeBound (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  genusEq : genus2 (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, GoodReductionWithPrimitiveCoord K (AlgebraicClosure F) L l

attribute [instance] Datum3.fieldInst3 Datum3.numberField Datum3.importedKappa3 Datum3.extensionFieldInst Datum3.algebraInst Datum3.towerInst
  Datum3.algebraKL Datum3.algebraClosureL Datum3.towerFKL Datum3.towerFClosureL Datum3.isPushout Datum3.fn

abbrev gridDimension (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace Datum3

variable {g d : ℕ} (X : Datum3 g d)

abbrev closure2 : Type := AlgebraicClosure X.F

abbrev indexedComponent (n : ℕ) : Submodule X.F X.K := descendedPluricanonicalSpace X.F X.closure2 X.L X.x n

abbrev levelLattice (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).levelLattice X.x n

abbrev size : ℝ := conductorSize2 X.F X.S

def hasNoSmallResidueChars (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure IsHeightBoundedBasis (J : ℝ) (e : Fin (gridDimension g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.indexedComponent 4
  sizeBound7 : HasBoundedProductCoordinates X.F (8 * g - 8) e J

structure IsIntegralSpanningBasis (J : ℝ) (e : Fin (gridDimension g d) → X.K) : Prop extends X.IsHeightBoundedBasis J e where
  unitSublatticeEq : ∀ l (hl : l ∉ X.S), localIntegralSpan l e = X.levelLattice l hl 4

def hasControlledLatticePair (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (alpha2 : Fin n' → ℝ),
    IsReducedBasis (X.indexedComponent 4) Λ N (Real.exp B) f lam ∧
    IsReducedBasis (X.indexedComponent (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' alpha2 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.levelLattice l hl 4 ∧
      ∀ s ∈ X.levelLattice l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.indexedComponent 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.indexedComponent 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ alpha2 a

end Datum3

def UniformSmallSizeEstimate : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : Datum3 g d, X.hasNoSmallResidueChars c →
    ∀ (J : ℝ) (e : Fin (gridDimension g d) → X.K), X.IsIntegralSpanningBasis J e → X.size ≤ ρ * J → X.hasControlledLatticePair (δ * J)

end ArithmeticCore.FrobeniusProjectiveFiltration
