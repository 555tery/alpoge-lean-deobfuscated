/- Reading edition
Identifies multivariate polynomials with univariate polynomials over the subalgebra
avoiding one variable, proving the inverse isomorphism and compatibility with partial
derivatives, and tracks exact weights of monomials, products, determinants and
coefficients.
-/

module
public import P.CoordinateModels.W.WittExponentialCoefficientIdentities
public import P.CoordinateModels.S.SaturationAndDerivationIterates

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev IsAdapted (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem X_mem_avoiding {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ IsAdapted K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (IsAdapted K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, X_mem_avoiding h⟩

variable (K) in
def ε (y : σ) : Polynomial (IsAdapted K y) →ₐ[IsAdapted K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem toPoly_X_self : θ K y (X y) = Polynomial.X := by simp [θ]

theorem toPoly_X_ne {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, X_mem_avoiding h⟩ := by simp [θ, h]

theorem toPoly_coe (a : IsAdapted K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact toPoly_X_ne hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem fromPoly_X : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem fromPoly_C (a : IsAdapted K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem fromPoly_toPoly (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (toPoly_coe (algebraMap K (IsAdapted K y) c))).trans (fromPoly_C _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, toPoly_X_self, fromPoly_X]
    · rw [toPoly_X_ne h, fromPoly_C]

theorem toPoly_fromPoly (f : Polynomial (IsAdapted K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, fromPoly_C, fromPoly_X, toPoly_coe, toPoly_X_self]

theorem toPoly_pderiv (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (IsAdapted K y) c) := toPoly_coe (algebraMap K (IsAdapted K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, toPoly_X_self, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [toPoly_X_ne h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem monomial_erase_mem (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ IsAdapted K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (X_mem_avoiding ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem toPoly_monomial (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_mem a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, toPoly_X_self, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact toPoly_coe ⟨_, monomial_erase_mem a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem multiIndexWeight_single (v : CoordIndex dep) (k : ℕ) : indexWeight p ω (Finsupp.single v k) =
    k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_mem_exactWeight {a : WittMultiIndex dep} {γ : ℝ} (h : indexWeight p ω a = γ) (c : K) :
    monomial a c ∈ exactWeight p dep K ω γ := by
  classical
  refine mem_exactWeight_iff.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem prod_mem_exactWeight {κ : Type} (s : Finset κ) {f : κ → CoordPolynomial K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ exactWeight p dep K ω (g i)) : ∏ i ∈ s, f i ∈ exactWeight p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomial_mem_exactWeight (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedHomog_mul_mem (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem det_mem_exactWeight {n : ℕ} {M : Matrix (Fin n) (Fin n) (CoordPolynomial K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ exactWeight p dep K ω (r i - c k)) : M.det ∈ exactWeight p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prod_mem_exactWeight _ fun i _ => h (s i) i) _

theorem toPoly_coeff_mem_exactWeight {y : CoordIndex dep} {Q : CoordPolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : CoordPolynomial K dep) ∈ exactWeight p dep K ω (γ - k * (ω y.1.1 * coordWeight p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [toPoly_monomial, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_mem_exactWeight ?_ _
    rw [← mem_exactWeight_iff.1 h a ha, ← hk, ← multiIndexWeight_single, eq_sub_iff_add_eq, ← multiIndexWeight_add,
        Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
