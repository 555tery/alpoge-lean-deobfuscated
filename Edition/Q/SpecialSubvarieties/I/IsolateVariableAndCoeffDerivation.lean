/- Reading edition
Defines the map rewriting a multivariate polynomial as a univariate polynomial in one
chosen variable, proves evaluation at that variable inverts it, and gives a chain rule for
derivations applied to polynomial evaluation.
-/

module
public import Q.SpecialSubvarieties.W.WittAuxiliaryPolynomialSetup

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittAuxiliary
namespace WeightedPoly
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def doubleLowerThreshold (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

private theorem isolateVar_X_apply (v u : σ) : doubleLowerThreshold (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [doubleLowerThreshold]

private theorem isolateVar_C (v : σ) (a : k) : doubleLowerThreshold (k := k) v (C a) = Polynomial.C (C a) := by
  simp [doubleLowerThreshold, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem isolateVar_X (v : σ) : doubleLowerThreshold (k := k) v (X v) = Polynomial.X := by
  simp [isolateVar_X_apply]
theorem eval_isolateVar (v : σ) (f : MvPolynomial σ k) : (doubleLowerThreshold v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [isolateVar_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, isolateVar_X_apply]
    split_ifs with h <;> simp [h]
theorem isolateVar_of_not_mem {v : σ} {s : Set σ} (hWitness : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : doubleLowerThreshold v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, isolateVar_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, isolateVar_X_apply, if_neg (fun h : (u : σ) = v => hWitness (h ▸ u.2)),
      Polynomial.C_mul]
def CoeffsIn (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem CoeffsIn.add (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem CoeffsIn.sub2 (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem CoeffsIn.mul (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem CoeffsIn.C {a : MvPolynomial σ k} (ha : a ∈ S) : CoeffsIn S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem CoeffsIn.X_pow2 (m : ℕ) : CoeffsIn S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem CoeffsIn.X : CoeffsIn S Polynomial.X := by
  simpa using CoeffsIn.X_pow2 (S := S) 1
theorem CoeffsIn.derivative2 (hP : CoeffsIn S P) : CoeffsIn S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem isolateVar_coeffsIn {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    CoeffsIn (supported k (s \ {v})) (doubleLowerThreshold v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, isolateVar_C]
    exact CoeffsIn.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, isolateVar_X_apply]
    refine hp.mul ?_
    split_ifs with h
    exacts [CoeffsIn.X, CoeffsIn.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem isolateVar_eval_of_coeffsIn {v : σ} {s : Set σ} (hWitness : v ∉ s) (hP : CoeffsIn (supported k s) P) :
    doubleLowerThreshold v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, isolateVar_X, isolateVar_of_not_mem hWitness (hP r)]
theorem eq_zero_of_eval_X_eq_zero {v : σ} {s : Set σ} (hWitness : v ∉ s) (hP : CoeffsIn (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← isolateVar_eval_of_coeffsIn hWitness hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def coeffDerivation (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeffDerivation_coeff (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (coeffDerivation δ P).coeff r = δ (P.coeff r) := by
  simp only [coeffDerivation, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem derivation_eval_chain_rule (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (coeffDerivation δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hDerivAdd : ∀ P Q : A[X], coeffDerivation δ (P + Q) = coeffDerivation δ P + coeffDerivation δ Q := fun P Q => by
    ext; simp [coeffDerivation_coeff]
  have hDerivMonomial : ∀ n (a : A), coeffDerivation δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [coeffDerivation_coeff, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, hDerivAdd, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [hDerivMonomial, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end WeightedPoly
end WittAuxiliary
