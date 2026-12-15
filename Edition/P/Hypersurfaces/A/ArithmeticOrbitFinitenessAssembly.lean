/- Reading edition
Packages inertia finiteness, holomorphic cover sections, monodromy generation, and
stabilizer bounds into an implication structure, combining them with substitution,
trace-dual, and geometric orbit hypotheses to prove finitely generated inertia finiteness
and integral form finiteness.
-/

import P.Hypersurfaces.S.SpecializationAndGeometricOrbits
import P.Hypersurfaces.I.IntegralSmoothFormFinitenessStatement

noncomputable section

open Polynomial IntermediateField

namespace SmoothHypersurfaces2

def ActsTriviallyOnResidueField {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def IsFixedByInertiaOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, ActsTriviallyOnResidueField O σ → σ y = y

def BoundedDegreeUnramifiedFiniteness (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → IsFixedByInertiaOver T y → y ∈ M

def algConstantField (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def InertiaLift : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (valRing5 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), ActsTriviallyOnResidueField valRing5 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = valRing5 ∧ ActsTriviallyOnResidueField O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def BoundedUnramifiedGaloisClosure : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, IsFixedByInertiaOver T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, IsFixedByInertiaOver T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, ActsTriviallyOnResidueField O σ → σ = 1

def RatInertiaFiniteness : Prop := BoundedDegreeUnramifiedFiniteness ℚ

def FiniteExtInertiaFiniteness : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  BoundedDegreeUnramifiedFiniteness K₀ → BoundedDegreeUnramifiedFiniteness K

def FinitePunctureCoverAndPolynomialExtension : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure IsFreeAffineCover (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  transcendental2 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def IsHolomorphicSection {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def LocalHolomorphicSections : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), IsFreeAffineCover k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ IsHolomorphicSection x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def ConvexHolomorphicSections : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), IsFreeAffineCover k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, IsHolomorphicSection x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, IsHolomorphicSection x U Φ → IsHolomorphicSection x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def BoundedMonodromyGenerators : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), IsFreeAffineCover k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def UnramifiedGaloisGenerators : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, ActsTriviallyOnResidueField O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ algConstantField k Ω

def BoundedPermSubgroupOrder : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def FinitenessOverClosure : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, IsFixedByInertiaOver T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → IsFixedByInertiaOver T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ algConstantField k Ω

def UnramifiedConstantsDescent : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (IsFixedByInertiaOver T (c : Ω) → IsFixedByInertiaOver T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def ConstantAdjoinDescent : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def RatFuncInertiaFiniteness : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], BoundedDegreeUnramifiedFiniteness k → BoundedDegreeUnramifiedFiniteness (RatFunc k)

def FinitelyGenInertiaFiniteness : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → BoundedDegreeUnramifiedFiniteness K

def IntegralChangeOfVariablesOfGoodReduction : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → GoodReduction3 O F → GoodReduction3 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def FiniteFormStabilizer : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  IsSmoothForm2 F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def GoodReductionOrbitFiniteness : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → BoundedDegreeUnramifiedFiniteness K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → GoodReduction3 O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure ArithmeticFinitenessSteps : Prop where
  hullInput : InertiaLift
  hull : InertiaLift → BoundedUnramifiedGaloisClosure
  hullReduction : TraceDualDenominatorBounds → BoundedUnramifiedGaloisClosure → RatInertiaFiniteness
  finiteExtension : FiniteExtInertiaFiniteness
  firstInput2 : FinitePunctureCoverAndPolynomialExtension
  localSections : LocalHolomorphicSections
  convexSections : LocalHolomorphicSections → ConvexHolomorphicSections
  monodromy : FinitePunctureCoverAndPolynomialExtension → ConvexHolomorphicSections → BoundedMonodromyGenerators
  generation : BoundedMonodromyGenerators → UnramifiedGaloisGenerators
  firstCompanionInput : BoundedPermSubgroupOrder
  companionExport2 : BoundedUnramifiedGaloisClosure → UnramifiedGaloisGenerators → BoundedPermSubgroupOrder → FinitenessOverClosure
  constants : InertiaLift → UnramifiedConstantsDescent
  irrational : ConstantAdjoinDescent
  companionReduction : BoundedUnramifiedGaloisClosure → FinitenessOverClosure → UnramifiedConstantsDescent → ConstantAdjoinDescent → RatFuncInertiaFiniteness
  finiteContainment : RatInertiaFiniteness → FiniteExtInertiaFiniteness → RatFuncInertiaFiniteness → FinitelyGenInertiaFiniteness
  fromSubstitution : SubstitutionLaws → IntegralChangeOfVariablesOfGoodReduction
  stabilizerCriterion : SubstitutionLaws → IntegralChangeOfVariablesOfGoodReduction → FiniteFormStabilizer
  finiteFormOrbits : SubstitutionLaws → IntegralChangeOfVariablesOfGoodReduction → FiniteFormStabilizer → GoodReductionOrbitFiniteness
  generated : SubstitutionLaws → GeometricOrbitFiniteness → FinitelyGenInertiaFiniteness → IntegralChangeOfVariablesOfGoodReduction → GoodReductionOrbitFiniteness → Quantitative2.FinitelyManyUpToEquivalence

theorem inertia_and_integral_form_finiteness (l : ArithmeticFinitenessSteps) (s : SubstitutionLaws) (t : TraceDualDenominatorBounds) (p : GeometricOrbitFiniteness) : FinitelyGenInertiaFiniteness ∧ Quantitative2.FinitelyManyUpToEquivalence :=
  have h := l.hull l.hullInput
  have a := l.finiteContainment (l.hullReduction t h) l.finiteExtension (l.companionReduction h (l.companionExport2 h
    (l.generation (l.monodromy l.firstInput2 (l.convexSections l.localSections))) l.firstCompanionInput) (l.constants l.hullInput) l.irrational)
  ⟨a, l.generated s p a (l.fromSubstitution s) (l.finiteFormOrbits s (l.fromSubstitution s) (l.stabilizerCriterion s (l.fromSubstitution s)))⟩

end SmoothHypersurfaces2
