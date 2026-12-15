/- Reading edition
Defines weighted homogenization, scaled substitutions and Witt relation families over an
extended index type, and states the homogenization, substitution and relation-lifting laws
combined into a constraint-reduction statement.
-/

import P.Arithmetic.E.ExtendedIndexSetupAndConstants
import P.Arithmetic.S.StageSubmoduleDefinition
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def extendedWeight (n k : ℕ) (τ : ι → ℝ) : ExtendedIndex2 ι φ s → ℝ
  | Sum.inl l => ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def special_sets_and_minimal_closure (n : ℕ) (hn : 0 < n) : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) := ⟨(pairGradingTwist, 0), hn⟩

def extendedWeightNat (n k : ℕ) (τ : ι → ℝ) : ExtendedIndex2 ι φ s → ℕ
  | Sum.inl l => ackermannBound2 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def scaledCoordWeight (n k : ℕ) (τ : ι → ℝ) (a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n) => extendedWeightNat n k τ v.1.1 * p ^ v.1.2) a

def LocalModels (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (special_sets_and_minimal_closure n hn) (N - scaledCoordWeight p n k τ a)) (F.coeff a)

def HeightNormalization (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :
    CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  LocalModels p K n k hn τ (p ^ (n - 1) * E) F

def pivotTailWitt (n : ℕ) : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(pairGradingTwist, j), h.2⟩ else 0

def truncatedInversePow (n levelStepCount : ℕ) : WittVector p (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((levelStepCount + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * pivotTailWitt
      (ι := ι) (φ := φ) (s := s) p K n ^ i

def scaledSubstitution (n k : ℕ) (τ : ι → ℝ) : CoordPolynomial K (fun _ : ι => n) →ₐ[K] CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow p K n
      (ackermannBound2 n k τ l))

def levelExponent (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(stageCount n k : ℝ) * γ j⌉₊ + n * k

def liftedConstraintPow (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
    ι => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def relationWittFamily (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    CoordinateFamily p (RelationIndex κ φ s) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n) :=
  fun i => aeval (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p)) (relationPolys n k τ ρ u i)
def slotFrobeniusPow (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ExtendedIndex2 ι φ s => n :=
  fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (stageChoice2 s j f))) ^ g j f
end

end ArithmeticCore.E.PositivelyHomogeneous

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def scaledWeightAtMost (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  restrictSupport K {a | scaledCoordWeight p n k τ a ≤ N}
def scaledWeightExact (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) :=
  restrictSupport K {a | scaledCoordWeight p n k τ a = N}
open Classical in
def dehomogenize6 (n : ℕ) (hn : 0 < n) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) →ₐ[K] CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) :=
  aeval fun v => if v = special_sets_and_minimal_closure n hn then 1 else X v
def slotIndicatorWeight : ExtendedIndex2 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def pivotFrobeniusPow (n : ℕ) (hn : 0 < n) : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n) := X (special_sets_and_minimal_closure n hn) ^ p ^ (n - 1)
def unitShiftedVariables (n : ℕ) : CoordinateFamily p (ExtendedIndex2 ι φ s) (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + pivotTailWitt p K n
  | l => wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K l
end

def degreeBudget2 (n k : ℕ) : ℕ := 3 * stageCount n k * k ^ 3

def HomogenizationLaws : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)),
  (F ∈ scaledWeightAtMost p K n k τ N → G ∈ scaledWeightAtMost p K n k τ N' → LocalModels p K n k hn τ (N + N') (F * G) =
      LocalModels p K n k hn τ N F * LocalModels p K n k hn τ N' G) ∧
  LocalModels (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (special_sets_and_minimal_closure n hn) ^ N' ∧
  LocalModels p K n k hn τ N (F + G) = LocalModels p K n k hn τ N F + LocalModels p K n k hn τ N G ∧
  (∀ c : K, LocalModels p K n k hn τ N (c • F) = c • LocalModels p K n k hn τ N F) ∧
  (F ∈ scaledWeightAtMost p K n k τ N → LocalModels p K n k hn τ N F ∈ scaledWeightExact p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weightAtMost p _ K 1 d → LocalModels p K n k hn τ N F ∈ weightAtMost p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weightAtMost p _ K (slotIndicatorWeight (ι := ι) (φ := φ) (s := s)) d →
      LocalModels p K n k hn τ N F ∈ weightAtMost p _ K slotIndicatorWeight d) ∧
  (∀ E : ℕ, F ∈ weightAtMost p _ K (extendedWeight n k τ) E ↔ F ∈ scaledWeightAtMost p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ scaledWeightExact p K n k τ N → LocalModels p K n k hn τ N (dehomogenize6 K n hn G) = G)

def SubstitutionLaws2 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : CoordPolynomial K (fun _ : ι => n)),
  scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (special_sets_and_minimal_closure n hn) = 0} ∧
  scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K slotIndicatorWeight 0 ∧
  (∀ d e : ℝ, P ∈ weightAtMost p _ K 1 d → P ∈ weightAtMost p _ K (fun l => (ackermannBound2 n k τ l : ℝ)) e →
    scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K (extendedWeight n k τ) (e + (n - 1) * d) ∧
    scaledSubstitution (s := s) (φ := φ) p K n k τ P ∈ weightAtMost p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, scaledSubstitution (s := s) (φ := φ) p K n k τ
      (wittFrobeniusSubstitution p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    wittFrobeniusSubstitution p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ExtendedIndex2 ι φ s) U))

def InversePowCoeffBounds : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime]
  (K : Type) [Field K] (levelStepCount : ℕ), ∀ j < n,
  (truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n levelStepCount).coeff j ∈ scaledWeightAtMost p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = pairGradingTwist ∧ 0 < v.1.2}

def WittMulSupportWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support,
    ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def BoundedConstraintReduction : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ)
      [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k,
    scaledSubstitution (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftedConstraintPow p n u g j f * A) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (extendedWeight n k τ) (degreeBudget2 n k) ∧
    HeightNormalization p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (degreeBudget2 n k)
        (scaledSubstitution (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (liftedConstraintPow p n u g j f * A)) ∈
      (Submodule.span _ {slotFrobeniusPow (s := s) p n g j f} ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k)
          (relationWittFamily (s := s) p n k τ ρ u)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (degreeBudget2 n k : ℝ))

def SlotBezoutIdentity : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
  (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ExtendedIndex2 ι φ s => n),
    α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
    1 = pivotFrobeniusPow p _ n hn ^ a * α + wittFrobeniusSubstitution p _ _ (X (hQBound8 j f 0)) ^ G * β +
      ((relationWittFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def RelationLiftMembership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (i : RelationIndex κ φ s),
  ((relationWittFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (relationPolys n k τ ρ u i)) ∧
    ((relationWittFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (hSecondCoord k)
        (relationWittFamily (s := s) p n k τ ρ u)

def ConstraintReductionAssembly : Prop := HomogenizationLaws → SubstitutionLaws2 → RelationLiftMembership → BoundedConstraintReduction

end ArithmeticCore.E.PositivelyHomogeneous

end

end

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous

section WittCoefficients
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem coeff_iterate_verschiebung_eq_zero_of_lt (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact coeff_iterate_verschiebung_eq_zero_of_lt x (by omega)

theorem exists_iterate_verschiebung_eq_pow [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := exists_iterate_verschiebung_eq_pow x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]

theorem truncate_verschiebung_pow_eq_zero [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := exists_iterate_verschiebung_eq_pow x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, coeff_iterate_verschiebung_eq_zero_of_lt y i.2]
  simp

end WittCoefficients

section binomial
variable {A : Type*} [CommRing A]

theorem one_add_pow_mul_neg_binomial_sum {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) *
        m ^ i = 1 := by
  obtain _ | n := n
  · have hOneEqZero : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one hOneEqZero.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have hPascal : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have hSumRec : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hPascal k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hSumRec, ih]

end binomial

end ArithmeticCore.E.PositivelyHomogeneous

end

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section Standard

theorem ev_eq_of_truncate_eq2 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : CoordinateFamily p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : CoordPolynomial K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : CoordIndex (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v =>
      (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem ev_ev_eq_ev_map {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {depPrime : ι' → ℕ} (z : CoordinateFamily p ι' K)
    (R : CoordinateFamily p ι (CoordPolynomial K depPrime)) (P : CoordPolynomial K dep) :
    ev K depPrime z (ev K dep R P) = ev K dep (CoordinateFamily.map (ev K depPrime z).toRingHom R) P := by
  change (ev K depPrime z).comp (aeval fun v : CoordIndex dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, CoordinateFamily.map, WittVector.map_coeff]
  rfl

end Standard

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem truncate_one_add_pivotTail_eval [CharP K p] {n : ℕ} (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K) (hx : (x pairGradingTwist).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x pairGradingTwist) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j =>
      if j + 1 < n then (x pairGradingTwist).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
      (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [pivotTailWitt, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [pivotTailWitt, hy, WittVector.coeff_mk,
            dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [pivotTailWitt, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow_eq_zero]

theorem exists_truncate_scaled_variable_eval [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : CoordinateFamily p (ExtendedIndex2 ι φ s) K)
    (hx : (x pairGradingTwist).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K (Sum.inl l) * truncatedInversePow (ι := ι) (φ := φ) (s := s) p K n
            (ackermannBound2 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
          WittVector.truncate n (x pairGradingTwist) ^ ackermannBound2 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_one_add_pivotTail_eval (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((ackermannBound2 n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n
          (WittVector.map (ev K (fun _ : ExtendedIndex2 ι φ s => n) x).toRingHom
        (pivotTailWitt (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVariables, WittVector.coeff_mk,
          dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [truncatedInversePow, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_neg_binomial_sum hmn _

end scale

end ArithmeticCore.E.PositivelyHomogeneous

end

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem null_mono {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end ArithmeticCore.E.PositivelyHomogeneous

end

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem coeff_zero_pow_aeval_eq_frobenius_lift {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (wittVariables p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (CoordPolynomial K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoordPolynomial K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((wittFrobeniusSubstitution p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C)
            (((iterateFrobenius (CoordPolynomial K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
            (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem indexWeight_single_eq_one {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (v : CoordIndex (fun _ : σ => m + 1))
    (hWitness : v.1.2 = 0) : indexWeight p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, hWitness, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem relation_lift_membership : RelationLiftMembership := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hSpecialized := coeff_zero_pow_aeval_eq_frobenius_lift p (PrimeCoordinates.PrimeFieldClosure p) n (relationPolys (s := s) n k τ ρ u i)
  refine ⟨hSpecialized, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hOneLe : 1 ≤ hSecondCoord k := by
    have hOneLePow := Nat.one_le_pow 8 k hk
    unfold hSecondCoord
    omega
  let v : CoordIndex (fun _ : RelationIndex κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : RelationIndex κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hPowMem := indexWeight_single_eq_one (σ := RelationIndex κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hPowMem.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hPowMem]
    exact_mod_cast hOneLe
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X, Nat.add_sub_cancel]
    rfl

end ArithmeticCore.E.PositivelyHomogeneous

end
