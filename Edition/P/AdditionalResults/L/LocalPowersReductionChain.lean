/- Reading edition
Defines embedding index, inertial automorphisms and local l-th powers, states intermediate
discriminant and Kummer bounds, and assembles them into field-count, index-restricted
count and class group torsion bounds.
-/

module
public import P.AdditionalResults.B.BoundedDiscriminantPrimeSupportCount
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace DedekindLocal.LocalPowers
open NumberField Module IsDedekindDomain

open Classical in
def galoisIndex (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def IsInertia2 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def IsLocalLthPower {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def DiscriminantDividesPower : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def ExistsInertiaWithNonzeroIndex : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, IsInertia2 w σ ∧ galoisIndex K σ ≠ 0

def InertiaIndexDivisibility : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → IsInertia2 w σ →
    (p : ℤ) ^ galoisIndex K σ ∣ discr K

def DiscriminantIndexDivisibility : Prop := ∀ (K : EmbeddedNumberField) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def RootExtensionDiscriminantSupport : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    IsLocalLthPower m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def KummerCountBound : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def LocalPowerCountBound : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ IsLocalLthPower m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def DiscriminantBoundReduction3 : Prop := DiscriminantDividesPower → GeneratorCountEstimates → UnramifiedOutside
def UnramifiedConsequences : Prop := UnramifiedOutside → DiscriminantMultiplicity ∧ DiscriminantFiberSum
def IndexDivisibilityReduction : Prop := ExistsInertiaWithNonzeroIndex → InertiaIndexDivisibility → DiscriminantIndexDivisibility
def IndexUnramifiedReduction : Prop := DiscriminantIndexDivisibility → UnramifiedOutside → MalleUpper
def UnitRootCountingReduction : Prop := RootExtensionDiscriminantSupport → KummerCountBound → UnramifiedOutside → LocalPowerCountBound
def ClassGroupTorsionReduction : Prop := LocalPowerCountBound → ClassGroupTorsion2

theorem cases_of_input_bound (core : GeneratorCountEstimates) (dvd : DiscriminantDividesPower) (indexInput : ExistsInertiaWithNonzeroIndex) (le : InertiaIndexDivisibility) (root : RootExtensionDiscriminantSupport)
    (roots : KummerCountBound) (dvdInput : DiscriminantBoundReduction3) (multiplicity : UnramifiedConsequences) (index : IndexDivisibilityReduction)
    (indexBound : IndexUnramifiedReduction) (classes : UnitRootCountingReduction) (torsion : ClassGroupTorsionReduction) :
    UnramifiedOutside ∧ DiscriminantMultiplicity ∧ DiscriminantFiberSum ∧ MalleUpper ∧ ClassGroupTorsion2 :=
  have h := dvdInput dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, indexBound (index indexInput le) h, torsion (classes root roots h)⟩

end DedekindLocal.LocalPowers
