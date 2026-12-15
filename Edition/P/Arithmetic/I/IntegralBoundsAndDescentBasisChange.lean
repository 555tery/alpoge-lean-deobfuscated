/- Reading edition
Derives size estimates for integral powers, sums and scaled polynomial evaluations, bounds
extension degrees after adjoining roots, and constructs mutually inverse integer basis
matrices.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions
public import P.Arithmetic.D.DescentStateBoundMonotonicity

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent
open MvPolynomial IntermediateField

section Constants

theorem coeff_l1_norm_C2 {σ : Type} (c : ℤ) : coeffNatAbsSum5 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold coeffNatAbsSum5
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem small_poly_C {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : Small2 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [coeff_l1_norm_C2]; exact h⟩

theorem natAbs_le_of_constant_bound {X a : ℕ} {σ : Type} {c : ℤ} (h : Small2 X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← coeff_l1_norm_C2 (σ := σ)]; exact h.2

end Constants

section GrowthSection
variable (hIntegral59 : ComplexGrowthBoundProperties) {X s : ℕ} (hX : 2 ≤ X)
include hIntegral59 hX

theorem integral_size_mono {a b : ℕ} {y : IntegralFunctionRing s} (hy : HasComplexGrowthBound X a y) (hab : a ≤ b) : HasComplexGrowthBound X b y :=
  (hIntegral59 s X a b y y hX).1 hy hab

theorem integral_size_mul {a b : ℕ} {y y' : IntegralFunctionRing s} (hy : HasComplexGrowthBound X a y) (hy' : HasComplexGrowthBound X b y') : HasComplexGrowthBound X (a + b) (y * y') :=
  (hIntegral59 s X a b y y' hX).2.2.2.1 hy hy'

theorem integral_size_add {a b : ℕ} {y y' : IntegralFunctionRing s} (hy : HasComplexGrowthBound X a y) (hy' : HasComplexGrowthBound X b y') :
    HasComplexGrowthBound X (max a b + 1) (y + y') :=
  (hIntegral59 s X a b y y' hX).2.2.1 hy hy'

theorem integral_size_of_small_poly {b : ℕ} {P : IntegerPolynomialRing s} (h : Small2 X b P) : HasComplexGrowthBound X b (integralClosureInclusion P) :=
  (hIntegral59 s X b b 0 0 hX).2.2.2.2.1 P h

theorem integralSize_zero (a : ℕ) : HasComplexGrowthBound X a (0 : IntegralFunctionRing s) := by
  have h := integral_size_of_small_poly hIntegral59 hX (small_poly_C (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem integral_size_one : HasComplexGrowthBound X 0 (1 : IntegralFunctionRing s) := by
  have h := integral_size_of_small_poly hIntegral59 hX (small_poly_C (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem integral_size_pow {a : ℕ} {y : IntegralFunctionRing s} (hy : HasComplexGrowthBound X a y) : ∀ n : ℕ, HasComplexGrowthBound X (n * a) (y ^ n)
  | 0 => by simpa using integral_size_one hIntegral59 hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact integral_size_mul hIntegral59 hX (integral_size_pow hy n) hy

theorem integralSize_sum_range {a : ℕ} (f : ℕ → IntegralFunctionRing s) :
    ∀ n : ℕ, (∀ k < n, HasComplexGrowthBound X a (f k)) → HasComplexGrowthBound X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using integralSize_zero hIntegral59 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := integralSize_sum_range f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := integral_size_add hIntegral59 hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end GrowthSection

theorem coe_int_poly_embed {s : ℕ} (P : IntegerPolynomialRing s) :
    ((integralClosureInclusion P : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) = algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem integral_size_scaled_eval (hIntegral59 : ComplexGrowthBoundProperties) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (IntegerPolynomialRing s))
    (hq : SmallUnivariate X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : IntegralFunctionRing s)
    (hτ : HasComplexGrowthBound X β τ) :
    ∃ z : IntegralFunctionRing s, HasComplexGrowthBound X ((n + 1) * β + (n + 1)) z ∧ (z : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(τ : FunctionFieldAlgebraicClosure s)⟯ ∧
      ∀ (χ : IntegralFunctionRing s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp integralClosureInclusion) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), integralClosureInclusion (q.coeff k) * integralClosureInclusion (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine integralSize_sum_range hIntegral59 hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := integral_size_of_small_poly hIntegral59 hX (hq.2 k)
    have h2 := integral_size_pow hIntegral59 hX (integral_size_of_small_poly hIntegral59 hX (small_poly_C (σ := Fin s) hh)) (n - k)
    have h3 := integral_size_pow hIntegral59 hX hτ k
    refine integral_size_mono hIntegral59 hX (integral_size_mul hIntegral59 hX (integral_size_mul hIntegral59 hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have hTauMem : (τ : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(τ : FunctionFieldAlgebraicClosure s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : IntegerPolynomialRing s, ((integralClosureInclusion P : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(τ : FunctionFieldAlgebraicClosure s)⟯ := fun P => by
      rw [coe_int_poly_embed]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem hTauMem _)
  · intro χ c hc
    have hC : χ (integralClosureInclusion (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem exists_finite_extension {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hPMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hPMonic, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have hMinpolyDegreeLe : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hPMonic.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ hMinpolyDegreeLe

section PointDifferenceCriterion
variable {s r : ℕ} (e : Fin s → ℕ)

def inverseShearMatrix3 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def basisMatrix : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem mul_shift_inl_apply {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (inverseShearMatrix3 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [inverseShearMatrix3, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem row_update_apply {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (inverseShearMatrix3 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [inverseShearMatrix3, Matrix.mul_apply, Pi.single_apply]

theorem matrix_mul_inverse_eq_one : inverseShearMatrix3 (r := r) e * basisMatrix (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [mul_shift_inl_apply]
    simp [basisMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [row_update_apply]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [basisMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [basisMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]

def finSumFinShiftEquiv (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem basis_matrix_mul_inverse : basisMatrix (r := r) e * inverseShearMatrix3 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (finSumFinShiftEquiv s r).symm).mp (matrix_mul_inverse_eq_one e)

theorem column_update_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * basisMatrix (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [basisMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem column_update_zero {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * basisMatrix (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [basisMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem mul_shift_inr_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * basisMatrix (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [basisMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end PointDifferenceCriterion

end ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent
