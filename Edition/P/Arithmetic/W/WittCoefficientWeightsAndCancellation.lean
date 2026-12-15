/- Reading edition
Develops scaled coefficient weight bounds for Witt arithmetic and proves that cancelling a
power of a lifted variable reduces the weight bound by its weighted exponent.
-/

import P.Arithmetic.F.FrobeniusLiftDivisibility
import P.Arithmetic.W.WeightScaledAndVariableFreeFiltrations
import P.Arithmetic.W.WittArithmeticCoordinateWeights

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds)

namespace RootConstraintExpansion

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def CoeffWeightBounded2 (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (CoordPolynomial K (constDepthSucc ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weightAtMost p (constDepthSucc ι m) K ω (lam * p ^ j / p ^ m)

theorem mem_weight_le_of_le {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K (constDepthSucc ι m)} (h : Q ∈ weightAtMost p (constDepthSucc ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightAtMost p (constDepthSucc ι m) K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

theorem CoeffWeightBounded2.mono {ω : ι → ℝ} {lam lamLarger : ℝ} {x : WittVector p (CoordPolynomial K (constDepthSucc ι m))}
    (h : CoeffWeightBounded2 p K ι m ω lam x) (hle : lam ≤ lamLarger) : CoeffWeightBounded2 p K ι m ω lamLarger x := fun j hj =>
  mem_weight_le_of_le (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem CoeffWeightBounded2.mul (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoordPolynomial K (constDepthSucc ι m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg6 : 0 ≤ mu) (hx : CoeffWeightBounded2 p K ι m ω lam x) (hy : CoeffWeightBounded2 p K ι m ω mu y) :
    CoeffWeightBounded2 p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (constDepthSucc ι m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg6 hx hy j hj).1

theorem CoeffWeightBounded2.add (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoordPolynomial K (constDepthSucc ι m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg6 : 0 ≤ mu) (hx : CoeffWeightBounded2 p K ι m ω lam x) (hy : CoeffWeightBounded2 p K ι m ω mu y) :
    CoeffWeightBounded2 p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (constDepthSucc ι m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg6 hx hy j hj).2.1

theorem CoeffWeightBounded2.sub2 (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoordPolynomial K (constDepthSucc ι m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg6 : 0 ≤ mu) (hx : CoeffWeightBounded2 p K ι m ω lam x) (hy : CoeffWeightBounded2 p K ι m ω mu y) :
    CoeffWeightBounded2 p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (constDepthSucc ι m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg6 hx hy j hj).2.2

theorem CoeffWeightBounded2.const (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffWeightBounded2 p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (constDepthSucc ι m) m ω hω).2.2.1 c j

theorem CoeffWeightBounded2.wittVariables (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    CoeffWeightBounded2 p K ι m ω (ω l) (wittVariables p (constDepthSucc ι m) K l) :=
  (hW p K (constDepthSucc ι m) m ω hω).2.2.2 l rfl

theorem CoeffWeightBounded2.teichmuller2 (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) {c : CoordPolynomial K (constDepthSucc ι m)}
    (hc : c ∈ weightAtMost p (constDepthSucc ι m) K ω (lam / p ^ m)) : CoeffWeightBounded2 p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (constDepthSucc ι m) m ω hω).2.1 c lam hLamLowerBound hc

omit [Fact p.Prime] in
theorem CoeffWeightBounded2.coeff_zero_poly {lam : ℝ} {x : WittVector p (CoordPolynomial K (constDepthSucc ι m))} (h : CoeffWeightBounded2 p K ι m ω lam x) :
    x.coeff 0 ∈ weightAtMost p (constDepthSucc ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffWeightBounded2.pow (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam)
    {x : WittVector p (CoordPolynomial K (constDepthSucc ι m))} (hx : CoeffWeightBounded2 p K ι m ω lam x) (n : ℕ) :
    CoeffWeightBounded2 p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffWeightBounded2.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hLamLowerBound hx

theorem CoeffWeightBounded2.abelianProd (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (CoordPolynomial K (constDepthSucc ι m))) (hf : ∀ i ∈ s, CoeffWeightBounded2 p K ι m ω lam (f i)) :
    CoeffWeightBounded2 p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffWeightBounded2.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hLamLowerBound (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem exists_stage_representative_of_log [CharP K p] (hInv : BoundedWittInverseNumerator) (y : WittVector p (CoordPolynomial K (constDepthSucc ι m))) :
    ∃ w : WittVector p (CoordPolynomial K (constDepthSucc ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffWeightBounded2 p K ι m ω lam y →
        CoeffWeightBounded2 p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (constDepthSucc ι m) m y
  exact ⟨w, h1, fun ω lam hLamLowerBound hω hy j hj => h2 ω lam hLamLowerBound hω hy j hj⟩

end Algebra

section WittHeights
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev zeroCoordIndex3 (y : ι) : CoordIndex (constDepthSucc ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem frobenius_lift_X_pow_eq_monomial (y : ι) (N : ℕ) :
    wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N =
      monomial (Finsupp.single (zeroCoordIndex3 ι m y) (p ^ m * N)) 1 := by
  have h : wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) = X (zeroCoordIndex3 ι m y) ^ p ^ m := by
    simp [wittFrobeniusSubstitution, wittVariables, constDepthSucc, zeroCoordIndex3]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem index_weight_single_zero_coord [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    indexWeight p ω (Finsupp.single (zeroCoordIndex3 ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, constDepthSucc, zeroCoordIndex3]
  push_cast
  field_simp
  ring

theorem frobenius_lift_x_mem_weight_at_most2 (ω : ι → ℝ) (y : ι) : wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ∈ weightAtMost p (constDepthSucc ι m) K ω (ω y) := by
  have h := frobenius_lift_X_pow_eq_monomial (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), index_weight_single_zero_coord]
  simp

theorem weight_bound_of_lift_pow_mul (y : ι) (N : ℕ) {Q R : CoordPolynomial K (constDepthSucc ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N * R) (hmem : Q ∈ weightAtMost p (constDepthSucc ι m) K ω γ) :
    R ∈ weightAtMost p (constDepthSucc ι m) K ω (γ - N * ω y) := by
  rw [weightAtMost, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (zeroCoordIndex3 ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, frobenius_lift_X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdeg : indexWeight p ω (Finsupp.single (zeroCoordIndex3 ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [multiIndexWeight_add, index_weight_single_zero_coord] at hdeg
  show indexWeight p ω a ≤ γ - N * ω y
  linarith

end WittHeights

end RootConstraintExpansion
end ArithmeticCore.Flat.One
