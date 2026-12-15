/- Reading edition
Combines size estimates for products of powers and integer linear combinations to bound
the degree and coefficients of a homogenized polynomial substitution.
-/

module
public import P.Arithmetic.P.PolynomialSizeArithmetic
public import P.Arithmetic.P.PolynomialSubstitutionCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PositivelyHomogeneous
open Polynomial ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic

variable {τ ι : Type} [Fintype ι]

def homogeneousSubstitution4 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem eval2_homogeneous_substitution {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (homogeneousSubstitution4 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [homogeneousSubstitution4, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def ScaledSizeBound (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := Sized2 (k * d) (k * (b + k * d + 1)) F

theorem product_size_one (d b : ℕ) : ScaledSizeBound d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.ProductBoundFromSubmultiplicativity.bounded_one
  · exact bounded_zero5 0

theorem product_size_mul {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : ScaledSizeBound d b k X) (hF : Sized2 d b F) :
    ScaledSizeBound d b (k + 1) (X * F) := by
  refine sized_mono (sized_mul hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem product_size_mul_pow {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : ScaledSizeBound d b k X) (hF : Sized2 d b F) (j : ℕ) :
    ScaledSizeBound d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact product_size_mul ih hF

omit [Fintype ι] in
theorem product_size_prod_pow {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized2 d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : ScaledSizeBound d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using product_size_one d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact product_size_mul_pow ih (hA a) _

theorem product_size_mono {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : ScaledSizeBound d b k F) (hk : k ≤ k') : ScaledSizeBound d b k' F :=
  sized_mono h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem sized_sum_int_smul {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, Sized2 d b (T i)) : Sized2 d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.coeffAbsSum _ ≤ _
    refine (ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.SubstitutionBoundFromSumProduct.coeffAbsSum_sum_le
      ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.coeffAbsSum_add_subadditive s _).trans ?_
    have hCoeffLe14 : ∀ i ∈ s, ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.coeffAbsSum ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.coeffAbsSum ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.coeffAbsSum
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum hCoeffLe14
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem sized_homogenized_substitution {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : Bounded2 D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, Sized2 d b (A l)) (hB : Sized2 d b B) :
    Sized2 (D * d) (D * (b + D * d + 1) + D) (homogeneousSubstitution4 ρ A B D) := by
  classical
  have hCoeffLe14 : ∀ m ∈ ρ.support, ScaledSizeBound d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := product_size_mul_pow (product_size_prod_pow A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sized_sum_int_smul ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ hCoeffLe14
  exact sized_mono h le_rfl (by omega)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PositivelyHomogeneous
