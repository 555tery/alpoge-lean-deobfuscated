/- Reading edition
Defines functions on Witt-vector realizations of a ring, the zeroth and first coordinate
evaluations, and a degree filtration spanned by their products, proving monotonicity,
multiplicativity and a bigraded filtration structure.
-/

module
public import P.Arithmetic.W.WittPolynomialHeightBoundStatements
public import P.Arithmetic.W.WeightedPolynomialBifiltration

@[expose] public section

noncomputable section

open AuxiliaryTheory

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev WittPoint (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)

abbrev RealizationFunctionRing (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := WittPoint p A → PrimeCoordinates.PrimeFieldClosure p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def WittPoint.residueMap8 (x : WittPoint p A) : A →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff.comp x

variable (p) in
def residueEvaluation : A →+* RealizationFunctionRing p A := RingHom.pi fun x => x.residueMap8

variable (p) in
def firstWittCoeffFn (a : A) : RealizationFunctionRing p A := fun x => (x a).coeff 1

@[simp] theorem liftToZeroCoordinates_apply (a : A) (x : WittPoint p A) : residueEvaluation p a x = (x a).coeff 0 := rfl

variable (p) in
def weightedLevel (Z : Set A) (n : ℕ) : Submodule (PrimeCoordinates.PrimeFieldClosure p) (RealizationFunctionRing p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (residueEvaluation p)).prod * (t.map (firstWittCoeffFn p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem weighted_level_mono (hDataZ : Z ⊆ Z') (h : m ≤ n) : weightedLevel p Z m ≤ weightedLevel p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => hDataZ (hs z hz), fun z hz => hDataZ (ht z hz), hc.trans h, rfl⟩

theorem one_mem_weighted_level_zero : (1 : RealizationFunctionRing p A) ∈ weightedLevel p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem mul_mem_weighted_level {r s : RealizationFunctionRing p A} (hr : r ∈ weightedLevel p Z m) (hs : s ∈ weightedLevel p Z n) :
    r * s ∈ weightedLevel p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold weightedLevel at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem pow_mem_weighted_level {r : RealizationFunctionRing p A} (hr : r ∈ weightedLevel p Z m) (n : ℕ) : r ^ n ∈ weightedLevel p Z (n * m) := by
  induction n with
  | zero => simpa using one_mem_weighted_level_zero
  | succ n ih => simpa [pow_succ, add_mul] using mul_mem_weighted_level ih hr

theorem prod_mem_weighted_level {ι : Type} (s : Finset ι) {r : ι → RealizationFunctionRing p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ weightedLevel p Z (m i)) : ∏ i ∈ s, r i ∈ weightedLevel p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weighted_level_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weighted_level (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem liftToZero_mem_evaluatedFiltration {z : A} (hz : z ∈ Z) : residueEvaluation p z ∈ weightedLevel p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem firstWittCoeff_mem_evaluatedFiltration {z : A} (hz : z ∈ Z) : firstWittCoeffFn p z ∈ weightedLevel p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def wittEvaluationFiltration : RingBifiltration (RealizationFunctionRing p A) where
  F a b := if a < 0 then ⊥ else (weightedLevel p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (weighted_level_mono subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (one_mem_weighted_level_zero : (1 : RealizationFunctionRing p A) ∈ weightedLevel p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine weighted_level_mono subset_rfl ?_ (mul_mem_weighted_level hs ht)
    rw [mul_add]
    omega

theorem mem_wittEvaluationFiltration_iff {a b : ℕ} {r : RealizationFunctionRing p A} : r ∈ (wittEvaluationFiltration p Z).F a b ↔ r ∈ weightedLevel p Z (a + p * b) := by
  simp only [wittEvaluationFiltration, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def hasUniformFrobeniusBound {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : WittPoint p A, ∃ Φ : RealizationFunctionRing p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ weightedLevel p (Z f) (k * p), Φ = residueEvaluation p (β f) ^ p * r

end ArithmeticCore.FrobeniusProjectiveFiltration
