/- Reading edition
Defines derivative ideals, stabilizers and translated Taylor ideals, then formulates
sufficient geometric and counting hypotheses for the multiplicity degree bound.
-/

import Mathlib
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.Z

open CyclicIsogenyBounds.PeriodMethod

noncomputable section

def WeierstrassPairInjectiveModLattice : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def WeierstrassPAdditionFormula : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def WeierstrassPairSurjectivity : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section ModularRelations

variable {l : ℂ} (Λ : PeriodData l)

def curveIdeal : Ideal ArithmeticCompatibleForms :=
  Ideal.span (Set.range fun i : Fin 4 => conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i))

def vanishingIdeal5 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal ArithmeticCompatibleForms :=
  curveIdeal Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.iteratedDerivation4 κ (embedXVariables F)}

def avoidsCoordinateLattices (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.matrixBlock i).lattice

def scaledOrbitSet (p : Ideal ArithmeticCompatibleForms) : Set (Fin 4 → ℂ) :=
  {z | avoidsCoordinateLattices Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.energy z) b = 0}

theorem derivation_add2 (v w : Fin 4 → ℂ) : Λ.coordWeight (v + w) = Λ.coordWeight v + Λ.coordWeight w := by
  simp [PeriodData.coordWeight, add_smul, Finset.sum_add_distrib]

theorem directional_deriv_smul (c : ℂ) (v : Fin 4 → ℂ) : Λ.coordWeight (c • v) = c • Λ.coordWeight v := by
  simp [PeriodData.coordWeight, Finset.smul_sum, smul_smul]

theorem derivation_zero : Λ.coordWeight 0 = 0 := by
  simp [PeriodData.coordWeight]

def Stab (p : Ideal ArithmeticCompatibleForms) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.coordWeight v b ∈ p}
  add_mem' := by
    intro v w hWitness hw b hb
    show Λ.coordWeight (v + w) b ∈ p
    rw [derivation_add2, Derivation.add_apply]
    exact p.add_mem (hWitness b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [derivation_zero]
    simp
  smul_mem' := by
    intro c v hWitness b hb
    show Λ.coordWeight (c • v) b ∈ p
    rw [directional_deriv_smul, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (hWitness b hb)

end ModularRelations

def coordinateSubspace (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hWitness i hi
    simp [hWitness i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinateSubspace J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (coordinateSubspace J).subtype ∘ₗ Submodule.projectionOnto (coordinateSubspace J) V h

section HeightEstimates7

variable {l : ℂ} (Λ : PeriodData l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinateSubspace J) V) : ℕ :=
  Module.finrank ℂ (Λ.periodGraphPlane.map (proj h))

def coordinateLattice (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.productPeriodLattice ⊓ (coordinateSubspace J).toAddSubgroup

end HeightEstimates7

def multiDeriv {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def formalTaylorSeries2 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (multiDeriv δ μ b)

def hSupportCond (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section AuxiliaryBounds6

variable {l : ℂ} (Λ : PeriodData l)

def directionalTaylorSeries {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : ArithmeticCompatibleForms → MvPowerSeries (Fin n) ℂ :=
  formalTaylorSeries2 (fun j => Λ.coordWeight (u j)) (MvPolynomial.aeval (Λ.energy w)).toRingHom

def GeneralPosition2 (p : Ideal ArithmeticCompatibleForms) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ coordinateSubspace J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.matrixBlock i).lattice) ∧
    ∀ c : ℂ, periodVariable i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.matrixBlock i).lattice ∧ Λ.shiftedWeierstrassX3 i (p1 i) ≠ c ∧ Λ.shiftedWeierstrassX3 i (2 * p1 i) ≠ c

def IsAdmissibleExtension (p : Ideal ArithmeticCompatibleForms) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ scaledOrbitSet Λ p ∧ avoidsCoordinateLattices Λ (z - p1) ∧
    ∀ γ ∈ Γ, avoidsCoordinateLattices Λ (z + γ) ∧ ∀ i ∈ J, Λ.shiftedWeierstrassX3 i (p1 i + γ i) ≠ Λ.shiftedWeierstrassX3 i (z i - p1 i)

def translatedTaylorIdeal (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal ArithmeticCompatibleForms) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : ArithmeticCompatibleForms), IsAdmissibleExtension Λ p J Γ p1 z ∧ b ∈ vanishingIdeal5 Λ F n ∧
    f = directionalTaylorSeries Λ u (z + γ) b}

end AuxiliaryBounds6

abbrev PairedCoordinatePolynomial : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def hFixX (i : Fin 4) : PairedCoordinatePolynomial := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def fixCoord (i : Fin 4) : PairedCoordinatePolynomial := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def secondVariable (i : Fin 4) : PairedCoordinatePolynomial := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def fourthVariable (i : Fin 4) : PairedCoordinatePolynomial := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def terms (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def additionXNumerator (l : ℂ) (i : Fin 4) : PairedCoordinatePolynomial :=
  (fixCoord i - fourthVariable i) ^ 2 - (MvPolynomial.C (legendreA2Coeff l) + hFixX i + secondVariable i) * (hFixX i - secondVariable i) ^ 2

def spec (a : Fin 8 → ℂ) : PairedCoordinatePolynomial →ₐ[ℂ] ArithmeticCompatibleForms :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section IntegerWeights

variable {l : ℂ} (Λ : PeriodData l)

def rightCurveDerivation (i : Fin 4) : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial :=
  (2 * fourthVariable i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (secondVariable i) (Polynomial.derivative (Λ.toPoint2 i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def rightDirectionalDerivation (v : Fin 4 → ℂ) : Derivation ℂ PairedCoordinatePolynomial PairedCoordinatePolynomial := ∑ i, v i • rightCurveDerivation Λ i

def rightMixedDerivative (κ : Fin 2 → ℕ) : PairedCoordinatePolynomial → PairedCoordinatePolynomial :=
  (⇑(rightDirectionalDerivation Λ Λ.hWidthBound))^[κ 0] ∘ (⇑(rightDirectionalDerivation Λ Λ.periodVector3))^[κ 1]

def transformedPolynomial2 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : PairedCoordinatePolynomial :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (hFixX i - secondVariable i) ^ (2 * D - 2 * m i) * additionXNumerator l i ^ m i
      else secondVariable i ^ m i

def specializedTranslationPolynomials (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal ArithmeticCompatibleForms) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set ArithmeticCompatibleForms :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ IsAdmissibleExtension Λ p J Γ p1 z ∧
    b = spec (Λ.energy (z - p1)) (rightMixedDerivative Λ κ (transformedPolynomial2 l J D F))}

end IntegerWeights

def AlgebraicFunctionBasics : Prop :=
  ∀ (I : ℕ → Ideal ArithmeticCompatibleForms) (q : Ideal ArithmeticCompatibleForms), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal ArithmeticCompatibleForms, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : ArithmeticCompatibleForms, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def AlgebraicFunctionArith : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (z : Fin 4 → ℂ), avoidsCoordinateLattices Λ z →
    ∀ b ∈ curveIdeal Λ, MvPolynomial.aeval (Λ.energy z) b = 0

def DirectionalEvaluationDerivative : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (z v : Fin 4 → ℂ) (t : ℂ) (b : ArithmeticCompatibleForms), avoidsCoordinateLattices Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.energy (z + s • v)) b)
      (MvPolynomial.aeval (Λ.energy (z + t • v)) (Λ.coordWeight v b)) t

def ZeroSetStableUnderTranslation : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (p : Ideal ArithmeticCompatibleForms) (z v : Fin 4 → ℂ), z ∈ scaledOrbitSet Λ p → v ∈ Stab Λ p →
    avoidsCoordinateLattices Λ (z + v) → z + v ∈ scaledOrbitSet Λ p

def ProperStabilizerOfNonzeroPolynomial : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (p : Ideal ArithmeticCompatibleForms) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → embedXVariables F ∈ p →
    (scaledOrbitSet Λ p).Nonempty → Stab Λ p ≠ ⊤

def CoordinateCubicSeparability : Prop :=
  WeierstrassPairInjectiveModLattice → ∀ (l : ℂ) (Λ : PeriodData l) (i : Fin 4), (Λ.toPoint2 i).Separable

def StabilizerVanishesOnFixedCoordinate : Prop :=
  WeierstrassPairInjectiveModLattice → ∀ (l : ℂ) (Λ : PeriodData l) (p : Ideal ArithmeticCompatibleForms), p.IsPrime → curveIdeal Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), periodVariable i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def MatrixSubspaceSizeProperties : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = formalTaylorSeries2 δ α b

def TranslationSupportAndDegreeBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal ArithmeticCompatibleForms)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ specializedTranslationPolynomials Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (terms J) ∧ b.totalDegree ≤ 12 * D

def TranslationTaylorIdealEquality : Prop :=
  WeierstrassPAdditionFormula → ∀ (l : ℂ) (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal ArithmeticCompatibleForms)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ coordinateSubspace J) →
      (∀ γ ∈ Γ, γ ∈ coordinateSubspace J) → GeneralPosition2 Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (directionalTaylorSeries Λ u (p1 + γ) '' specializedTranslationPolynomials Λ F D n p J Γ p1) =
          translatedTaylorIdeal Λ F n p J Γ p1 u γ

def GeneralPositionPointExists : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (p : Ideal ArithmeticCompatibleForms), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, GeneralPosition2 Λ p J Γ p1

def TranslatedTaylorWeightedOrderBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal ArithmeticCompatibleForms)
    (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    vanishingIdeal5 Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.periodGraphPlane.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ translatedTaylorIdeal Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def TaylorIdealPowerContainmentModPowers : Prop :=
  WeierstrassPairSurjectivity → WeierstrassPairInjectiveModLattice → ∀ (l : ℂ) (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal ArithmeticCompatibleForms)
    (e : ArithmeticCompatibleForms) (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → curveIdeal Λ ≤ p → vanishingIdeal5 Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ vanishingIdeal5 Λ F n →
    (scaledOrbitSet Λ p).Nonempty → m = J.card → (∀ j, u j ∈ coordinateSubspace J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) → GeneralPosition2 Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, hSupportCond m ^ (4 * c) ≤ translatedTaylorIdeal Λ F n p J Γ p1 u γ ⊔ hSupportCond m ^ k

def NumberFieldHeights2 : Prop :=
  WeierstrassPairInjectiveModLattice → ∀ (l : ℂ) (Λ : PeriodData l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set ArithmeticCompatibleForms),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ coordinateSubspace J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ coordinateSubspace J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ') →
    p1 ∈ coordinateSubspace J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.matrixBlock i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (terms J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (directionalTaylorSeries Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, hSupportCond m ^ (4 * c) ≤ Ideal.span (directionalTaylorSeries Λ u (p1 + γ) '' L) ⊔ hSupportCond m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def DoublingFromDerivBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (coordinateSubspace J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.productPeriodLattice, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinateLattice Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem half_periods_avoid_lattices {l : ℂ} (Λ : PeriodData l) : avoidsCoordinateLattices Λ (fun i => Λ.periodVector i / 2) := by
  intro i
  fin_cases i <;>
    simp [PeriodData.periodVector, PeriodData.matrixBlock, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem derivative_ideal_mono {l : ℂ} (Λ : PeriodData l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    vanishingIdeal5 Λ F n ≤ vanishingIdeal5 Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def MultiplicityDegreeBoundReduction : Prop :=
  AlgebraicFunctionBasics → AlgebraicFunctionArith → ProperStabilizerOfNonzeroPolynomial → TranslationSupportAndDegreeBound → TranslationTaylorIdealEquality → GeneralPositionPointExists → TranslatedTaylorWeightedOrderBound → TaylorIdealPowerContainmentModPowers → NumberFieldHeights2 → DoublingFromDerivBound → WeierstrassPairInjectiveModLattice → WeierstrassPAdditionFormula → WeierstrassPairSurjectivity → MultiplicityDegreeBound

end

end CyclicIsogenyBounds.PeriodMethod.Z
