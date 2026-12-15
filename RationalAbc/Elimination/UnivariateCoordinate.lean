import RationalAbc.Certificates.Ideal
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A single coordinate as a univariate polynomial

Project 11, P.M64897. Original mathematics: Alpöge–Anonymous–Claude.
The two original algebra maps isolate one coordinate and reconstruct
the multivariate polynomial. The remaining declarations preserve the
original coefficient, derivative and exact-weight computations, including
the determinant weight formula. Only identifiers and standalone API
references are changed.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section Coordinate
variable {σ K : Type} [DecidableEq σ] [CommRing K]

-- Project 11 · P.M64897 · line 15 · w932892
variable (K) in
abbrev coordinateComplement (y : σ) : Subalgebra K (MvPolynomial σ K) :=
  MvPolynomial.supported K {u | u ≠ y}

-- Project 11 · P.M64897 · line 18 · w301686
omit [DecidableEq σ] in
theorem variable_mem_coordinateComplement {y u : σ} (h : u ≠ y) :
    (X u : MvPolynomial σ K) ∈ coordinateComplement K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

-- Project 11 · P.M64897 · line 22 · θ
variable (K) in
def isolateCoordinate (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (coordinateComplement K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, variable_mem_coordinateComplement h⟩

-- Project 11 · P.M64897 · line 26 · ε
variable (K) in
def restoreCoordinate (y : σ) : Polynomial (coordinateComplement K y) →ₐ[coordinateComplement K y] MvPolynomial σ K :=
  Polynomial.aeval (X y)

variable {y : σ}

-- Project 11 · P.M64897 · line 30 · w229663
theorem isolateCoordinate_X_self : isolateCoordinate K y (X y) = Polynomial.X := by simp [isolateCoordinate]

-- Project 11 · P.M64897 · line 32 · w727853
theorem isolateCoordinate_X_other {u : σ} (h : u ≠ y) :
    isolateCoordinate K y (X u) = Polynomial.C ⟨X u, variable_mem_coordinateComplement h⟩ := by
  simp [isolateCoordinate, h]

-- Project 11 · P.M64897 · line 34 · w432244
theorem isolateCoordinate_complement (a : coordinateComplement K y) :
    isolateCoordinate K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact isolateCoordinate_X_other hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

-- Project 11 · P.M64897 · line 43 · w283183
omit [DecidableEq σ] in
theorem restoreCoordinate_X : restoreCoordinate K y Polynomial.X = X y := Polynomial.aeval_X _

-- Project 11 · P.M64897 · line 46 · w540656
omit [DecidableEq σ] in
theorem restoreCoordinate_C (a : coordinateComplement K y) :
    restoreCoordinate K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

-- Project 11 · P.M64897 · line 48 · w027261
theorem restore_isolateCoordinate (Q : MvPolynomial σ K) :
    restoreCoordinate K y (isolateCoordinate K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    exact (congrArg (restoreCoordinate K y)
      (isolateCoordinate_complement (algebraMap K (coordinateComplement K y) c))).trans (restoreCoordinate_C _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, isolateCoordinate_X_self, restoreCoordinate_X]
    · rw [isolateCoordinate_X_other h, restoreCoordinate_C]

-- Project 11 · P.M64897 · line 58 · w619835
theorem isolate_restoreCoordinate (f : Polynomial (coordinateComplement K y)) :
    isolateCoordinate K y (restoreCoordinate K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      restoreCoordinate_C, restoreCoordinate_X, isolateCoordinate_complement, isolateCoordinate_X_self]

-- Project 11 · P.M64897 · line 64 · w657986
theorem isolateCoordinate_pderiv (Q : MvPolynomial σ K) :
    isolateCoordinate K y (pderiv y Q) = Polynomial.derivative (isolateCoordinate K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : isolateCoordinate K y (C c) = Polynomial.C (algebraMap K (coordinateComplement K y) c) :=
      isolateCoordinate_complement (algebraMap K (coordinateComplement K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, isolateCoordinate_X_self, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [isolateCoordinate_X_other h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

-- Project 11 · P.M64897 · line 76 · w320522
theorem monomial_erase_mem_coordinateComplement (a : σ →₀ ℕ) (c : K) :
    monomial (a.erase y) c ∈ coordinateComplement K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (variable_mem_coordinateComplement ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

-- Project 11 · P.M64897 · line 82 · w281451
theorem isolateCoordinate_monomial (a : σ →₀ ℕ) (c : K) :
    isolateCoordinate K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_mem_coordinateComplement a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, isolateCoordinate_X_self, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact isolateCoordinate_complement ⟨_, monomial_erase_mem_coordinateComplement a c⟩
end Coordinate

section Weight
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [CommRing K] {ω : ι → ℝ}

-- Project 11 · P.M64897 · line 95 · w221478
omit [Fact p.Prime] [DecidableEq ι] in
theorem indexWeight_single_weighted (v : WittCoordIdx dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

-- Project 11 · P.M64897 · line 99 · w636129
omit [DecidableEq ι] in
theorem monomial_mem_exactWeight_of_eq {a : WittMultiIndex dep} {γ : ℝ}
    (h : indexWeight p ω a = γ) (c : K) :
    monomial a c ∈ exactWeight p dep K ω γ := by
  classical
  refine mem_exactWeight_iff.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

-- Project 11 · P.M64897 · line 105 · w351428
omit [DecidableEq ι] in
theorem prod_mem_exactWeight {κ : Type} (s : Finset κ)
    {f : κ → WittCoordinatePolynomial K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ exactWeight p dep K ω (g i)) :
    ∏ i ∈ s, f i ∈ exactWeight p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomial_mem_exactWeight_of_eq (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact exactWeight_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

-- Project 11 · P.M64897 · line 115 · w044107
omit [DecidableEq ι] in
theorem det_mem_exactWeight {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (WittCoordinatePolynomial K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ exactWeight p dep K ω (r i - c k)) :
    M.det ∈ exactWeight p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prod_mem_exactWeight _ fun i _ => h (s i) i) _

-- Project 11 · P.M64897 · line 124 · w041302
theorem isolateCoordinate_coeff_exactWeight {y : WittCoordIdx dep}
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ}
    (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) :
    ((isolateCoordinate K y Q).coeff k : WittCoordinatePolynomial K dep) ∈
      exactWeight p dep K ω (γ - k * (ω y.1.1 * coordWeight p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [isolateCoordinate_monomial, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_mem_exactWeight_of_eq ?_ _
    rw [← mem_exactWeight_iff.1 h a ha, ← hk, ← indexWeight_single_weighted,
      eq_sub_iff_add_eq, ← indexWeight_add, Finsupp.erase_add_single]
  · exact zero_mem _
end Weight

end RationalAbcReading.Elimination
