/- Reading edition
Constructs scaled monic polynomials over the integral closure from unimodular integer
matrices, matches their complex images with rescaled rational polynomials, and recovers
coordinates polynomially from roots to derive a factorization statement.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions
public import P.Arithmetic.L.LiftingSpecializedMonicRoots

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms.FactorizationLift
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_field_adjoin_root_finrank_le (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', hMapEq12, hIndexWeightEq, hMon⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', hMon, by rw [← eval_map, hMapEq12, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← hIndexWeightEq]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x hMon.ne_zero
      (by rw [aeval_def, ← eval_map, hMapEq12, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem exists_field_adjoin_roots_finrank_le_pow (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p hMon hcoeff hRoot5 hIndexWeightEq
    obtain ⟨B₁, hCoeffBound30, hx₁, hFinSupp, hExtension18⟩ :=
      exists_field_adjoin_root_finrank_le A (x 0) (p 0) (hMon 0) (hcoeff 0) (hRoot5 0)
    obtain ⟨B, hBasis11, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => hMon _) (fun k j => hCoeffBound30 (hcoeff _ j)) (fun k => hRoot5 _) fun k => hIndexWeightEq _
    refine ⟨B, hCoeffBound30.trans hBasis11, Fin.cases (hBasis11 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (hExtension18.trans (Nat.mul_le_mul_left _ (hIndexWeightEq 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem scaleRoots_prod_X_sub_C {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def rootDegreeBound (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def partialSum2 (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def liftedSizeBound (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := partialSum2 G₁ (rootDegreeBound b) + rootDegreeBound b

theorem cumulativeSum_monotone (G : ℕ → ℕ) : Monotone (partialSum2 G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem le_partial_sum (G : ℕ → ℕ) (c : ℕ) : G c ≤ partialSum2 G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem coeff_l1_norm_const {σ : Type} (n : ℤ) : coeffNatAbsSum5 (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [coeffNatAbsSum5, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem coeff_l1_norm_var {σ : Type} (j : σ) : coeffNatAbsSum5 (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [coeffNatAbsSum5, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : ComplexGrowthBoundProperties) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem integral_size_int_cast2 {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : HasComplexGrowthBound X a (n : IntegralFunctionRing s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [coeff_l1_norm_const]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem integral_size_coord_var (j : Fin s) : HasComplexGrowthBound X 1 (integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [coeff_l1_norm_var, pow_one]; omega⟩

theorem integral_size_mono {a c : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (hac : a ≤ c) : HasComplexGrowthBound X c y :=
  (hH s X a c y y hX).1 h hac

theorem integral_size_finset_sum {ι : Type} (t : Finset ι) (f : ι → IntegralFunctionRing s) {a : ℕ}
    (h : ∀ i ∈ t, HasComplexGrowthBound X a (f i)) : HasComplexGrowthBound X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using integral_size_int_cast2 (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem integral_size_mul {a c : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X c y') :
    HasComplexGrowthBound X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem coeff_monic_polynomial_of_coeffs {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro hkLeLam
      exact absurd (Fin.ext hkLeLam.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro hkLeLam; exact absurd (hkLeLam ▸ l.2) h, add_zero]

theorem monic_poly_monic_and_natDegree {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem map_eval_coe_of_isRoot {s : ℕ} {p : Polynomial (IntegralFunctionRing s)} {z : IntegralFunctionRing s} (h : p.IsRoot z) :
    (p.map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s))).eval (z : FunctionFieldAlgebraicClosure s) = 0 := by
  rw [eval_map, show (z : FunctionFieldAlgebraicClosure s) = algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem prod_X_sub_C_isRoot {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem matrix_mul_one_cast_entry {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section ReductionCompatible

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def scaleWeights (S : SumProductState H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def coordinateVector (w : Fin r → IntegralFunctionRing s) : Fin s ⊕ Fin r → IntegralFunctionRing s :=
  Sum.elim (fun j => integralClosureInclusion (MvPolynomial.X j)) w

def recoveredCoeff (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) (l : Fin d) : IntegralFunctionRing s :=
  ∑ o, ((scaleWeights S o * S.right l o : ℤ) : IntegralFunctionRing s) * coordinateVector w o

def scaledPolyCoeff (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) (l : Fin d) : IntegralFunctionRing s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : IntegralFunctionRing s) * recoveredCoeff S w l

def scaledMonicPoly2 (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) : Polynomial (IntegralFunctionRing s) :=
  X ^ d + ∑ l : Fin d, C (scaledPolyCoeff S w l) * X ^ (l : ℕ)

theorem embed_recovered_coeff_eq (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) (χ : IntegralFunctionRing s →+* ℂ)
    (hχ : ∀ j, χ (integralClosureInclusion (MvPolynomial.X j)) = (S.leftCoordinateMap j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (recoveredCoeff S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (scaleWeights S o : ℂ) * χ (coordinateVector w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [scaleWeights, coordinateVector, hχ, SumProductState.leftCoordinateMap]
    · simp [scaleWeights, coordinateVector, hw]
  rw [recoveredCoeff, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((scaleWeights S o * S.right l o : ℤ) : ℂ) * χ (coordinateVector w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [matrix_mul_one_cast_entry (R := ℂ) S.inv.2.1]
        simp

theorem left_mul_recovered_coeff_eq (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * recoveredCoeff S w l = S.scale * integralClosureInclusion (MvPolynomial.X j) := by
  classical
  simp_rw [recoveredCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * (((scaleWeights S o * S.right l o : ℤ) : IntegralFunctionRing s) *
        coordinateVector w o)
      = ∑ o, (scaleWeights S o : IntegralFunctionRing s) * (∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * (S.right l o : IntegralFunctionRing s)) *
          coordinateVector w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * integralClosureInclusion (MvPolynomial.X j) := by
        simp_rw [matrix_mul_one_cast_entry (R := IntegralFunctionRing s) S.inv.1]
        simp [scaleWeights, coordinateVector]

theorem scaled_poly_map_eq_scaleRoots (S : SumProductState H b s r a) (w : Fin r → IntegralFunctionRing s) (χ : IntegralFunctionRing s →+* ℂ)
    (hχ : ∀ j, χ (integralClosureInclusion (MvPolynomial.X j)) = (S.leftCoordinateMap j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (scaledMonicPoly2 S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have hIndexWeightEq : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, scaledMonicPoly2, coeff_monic_polynomial_of_coeffs, coeff_scaleRoots, hIndexWeightEq, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, scaledPolyCoeff, map_mul, map_intCast, embed_recovered_coeff_eq S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases projHeight_factorial : k = d
    · have h1 : p.coeff k = 1 := by rw [projHeight_factorial, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true projHeight_factorial), h1, projHeight_factorial, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false projHeight_factorial), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end ReductionCompatible

theorem pow_le_rootDegreeBound (b : ℕ) : b ^ (3 * b) ≤ rootDegreeBound b := by
  unfold rootDegreeBound
  omega

theorem quadratic_le_rootDegreeBound (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ rootDegreeBound b := by
  unfold rootDegreeBound
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem exists_poly_coord_of_roots {H b s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState H b s r a)
    (w : Fin r → IntegralFunctionRing s) (y : Fin d → IntegralFunctionRing s) (hEvalY : scaledMonicPoly2 S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : FunctionFieldAlgebraicClosure s) / S.scale) P =
      ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) := by
  classical
  have hinj : Function.Injective (algebraMap (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)) := by
    rw [IsScalarTower.algebraMap_eq (IntegerPolynomialRing s) (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)]
    exact (algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)).injective.comp (IsFractionRing.injective _ _)
  have hFourK : (S.scale : FunctionFieldAlgebraicClosure s) ≠ 0 := by
    rw [← map_intCast (algebraMap (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.leadingBound.1)
  have hqBound := (monic_poly_monic_and_natDegree (scaledPolyCoeff S w)).2
  set xs : Fin d → FunctionFieldAlgebraicClosure s := fun i => (y i : FunctionFieldAlgebraicClosure s) / S.scale with hxs
  have hProdBound : ∏ i, (X - C (xs i)) =
      ((scaledMonicPoly2 S w).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s))).scaleRoots (S.scale : FunctionFieldAlgebraicClosure s)⁻¹ := by
    rw [hEvalY, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [scaleRoots_prod_X_sub_C]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((scaledMonicPoly2 S w).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)) Subtype.val_injective]
    exact hqBound
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) (recoveredCoeff S w l) / S.scale := by
    intro l
    rw [hProdBound, coeff_scaleRoots, hnd, coeff_map, scaledMonicPoly2, coeff_monic_polynomial_of_coeffs, dif_pos l.2,
      scaledPolyCoeff, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : FunctionFieldAlgebraicClosure s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ hFourK
    field_simp
  have hCoeffEq34 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : FunctionFieldAlgebraicClosure s) *
          (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) (recoveredCoeff S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← hCoeffEq34, hcoeff,
          eq_intCast]
    _ = algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) (∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * recoveredCoeff S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) := by
        rw [left_mul_recovered_coeff_eq, map_mul, map_intCast]
        field_simp
        rfl

theorem factorization_statement_of_bounds (hCP : EmbeddingHeightEstimate) (hPAux : ComplexSpecializationExists) (hH : ComplexGrowthBoundProperties)
    (hR : MonicRootGrowthBound) (hRs : MonicFactorizationLifting) {G₁ : ℕ → ℕ}
    (hDetermined2 : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → BoundedPrimitiveElement G) {G : ℕ → ℕ}
    (hG : ∀ b, liftedSizeBound G₁ b ≤ G b) : IntegralTupleConstruction G := by
  intro N b s r d F _ _ x₀ S σ hd hsr hdNonneg hN hdb
  classical
  have hBAux2 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := hdNonneg.trans_le hdb
  have hbG : rootDegreeBound b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := hPAux s fun j => ((S.leftCoordinateMap j : ℚ) : ℂ)
  have hChi10 : χ.comp integralClosureInclusion = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * lmulCharpolyCoeffs d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : IntegralFunctionRing s, ((S.eqn i).map integralClosureInclusion).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * lmulCharpolyCoeffs d x₀ l) := by
    intro i
    refine polynomial_root_lifting s _ χ _ ((S.entries2 i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, hChi10, ← hom_eval₂, (S.entries2 i).2.2, map_zero]
  choose w hIntegral52 hCharpolyMonic2 using hw
  have hwH : ∀ i, HasComplexGrowthBound N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.entries2 i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.entries2 i).2.1.2 k))
      (hIntegral52 i)
  obtain ⟨hqm, hqBound⟩ : (scaledMonicPoly2 S w).Monic ∧ (scaledMonicPoly2 S w).natDegree = d :=
    monic_poly_monic_and_natDegree (scaledPolyCoeff S w)
  have hMapEq12 : (scaledMonicPoly2 S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [scaled_poly_map_eq_scaleRoots S w χ hχ hCharpolyMonic2 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), hCP F σ x₀ hd,
      scaleRoots_prod_X_sub_C]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, hEvalY, hChart2⟩ := hRs s d (scaledMonicPoly2 S w) χ (fun i => S.scale * σ i x₀) hqm hMapEq12
  have hGH2 : ∀ o, HasComplexGrowthBound N (b + 1) (coordinateVector w o) := by
    rintro (j | i)
    · exact integral_size_mono hH hN (integral_size_coord_var hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (scaleWeights S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [scaleWeights] using S.leadingBound.2
    · simpa [scaleWeights] using hBAux2
  have hcHAux : ∀ l, HasComplexGrowthBound N (3 * b + 1 + d) (recoveredCoeff S w l) := by
    intro l
    have h := integral_size_finset_sum hH hN Finset.univ
      (fun o => ((scaleWeights S o * S.right l o : ℤ) : IntegralFunctionRing s) * coordinateVector w o) (a := 2 * b + (b + 1))
      fun o _ => integral_size_mul hH hN (integral_size_int_cast2 hH hN (hwt o l)) (hGH2 o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact integral_size_mono hH hN h (by omega)
  have hCoeffAbs : ∀ l, HasComplexGrowthBound N (b * b + (4 * b + 1)) (scaledPolyCoeff S w l) := by
    intro l
    refine integral_size_mul hH hN (integral_size_int_cast2 hH hN ?_) (integral_size_mono hH hN (hcHAux l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.leadingBound.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right hBAux2 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have hCoeffSize : ∀ k, HasComplexGrowthBound N (b * b + (4 * b + 1)) ((scaledMonicPoly2 S w).coeff k) := by
    intro k
    rw [scaledMonicPoly2, coeff_monic_polynomial_of_coeffs]
    split_ifs
    · exact hCoeffAbs _
    · simpa using integral_size_int_cast2 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using integral_size_int_cast2 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have hyHeight : ∀ i, HasComplexGrowthBound N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm hCoeffSize (by rw [hEvalY]; exact prod_X_sub_C_isRoot y i)
  have hnNonneg : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, hZetaRoot, hZetaEq3⟩ := polynomial_root_lifting s (X ^ d.factorial - C 1 : Polynomial (IntegralFunctionRing s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 hnNonneg) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ hnNonneg).pow_eq_one, sub_self])
  have hZetaPow : ζ ^ d.factorial = 1 := by
    have h := hZetaRoot
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have hPair2 : ∀ n : ℤ, n.natAbs ≤ 1 → HasComplexGrowthBound N 0 (n : IntegralFunctionRing s) := fun n hn =>
    integral_size_int_cast2 hH hN (by simpa using hn)
  have hZetaProperty : HasComplexGrowthBound N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 hnNonneg) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using hPair2 0 (by simp)
        | simpa using hPair2 1 (by simp)
        | simpa using hPair2 (-1) (by simp)) hZetaRoot
  obtain ⟨A₁, -, hAdjoin6, hFinSupp, hExtension18⟩ := exists_field_adjoin_roots_finrank_le_pow b r
    (⊥ : IntermediateField (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)) (fun i => (w i : FunctionFieldAlgebraicClosure s))
    (fun i => (S.eqn i).map (algebraMap (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s))) (fun i => (S.entries2 i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (IntegerPolynomialRing s) (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (IntegerPolynomialRing s) (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s), ← Polynomial.map_map]
      exact map_eval_coe_of_isRoot (hIntegral52 i))
    (fun i => natDegree_map_le.trans (S.entries2 i).2.1.1)
  haveI := hFinSupp
  obtain ⟨A₂, hAdm12, hRootMem6, hFinite9, hFiniteAux5⟩ := exists_field_adjoin_root_finrank_le A₁ (ζ : FunctionFieldAlgebraicClosure s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 hnNonneg)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val hZetaPow
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := hFinite9
  have hT : ∀ P : IntegerPolynomialRing s, ((integralClosureInclusion P : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (IntegerPolynomialRing s) (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) P).symm.trans
      (IsScalarTower.algebraMap_apply (IntegerPolynomialRing s) (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) P)
  have hOrbitMem3 : ∀ o, (coordinateVector w o : FunctionFieldAlgebraicClosure s) ∈ A₂ := by
    rintro (j | i)
    · show ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact hAdm12 (hAdjoin6 i)
  have hMapCoeffMem : ∀ k, ((scaledMonicPoly2 S w).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, scaledMonicPoly2, coeff_monic_polynomial_of_coeffs]
    split_ifs
    · rw [scaledPolyCoeff, recoveredCoeff, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (hOrbitMem3 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, hLevelBound11, hSubalg, hClosure20, hResidue9⟩ := exists_field_adjoin_roots_finrank_le_pow d d A₂
    (fun i => (y i : FunctionFieldAlgebraicClosure s)) (fun _ => (scaledMonicPoly2 S w).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)))
    (fun _ => hqm.map _) (fun _ => hMapCoeffMem)
    (fun i => map_eval_coe_of_isRoot (by rw [hEvalY]; exact prod_X_sub_C_isRoot y i))
    (fun _ => natDegree_map_le.trans hqBound.le)
  have hIneq : Module.finrank (RationalFunctionField4 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at hExtension18
    rw [natDegree_X_pow_sub_C] at hFiniteAux5
    calc Module.finrank (RationalFunctionField4 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          hResidue9.trans (Nat.mul_le_mul_right _ (hFiniteAux5.trans (Nat.mul_le_mul_right _ hExtension18)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → IntegralFunctionRing s := Fin.cases ζ y
  have hGMem11 : ∀ k, (g k : FunctionFieldAlgebraicClosure s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hLevelBound11 hRootMem6
    · exact hSubalg i
  have hadj : Module.finrank (RationalFunctionField4 s) (adjoin (RationalFunctionField4 s) (Set.range fun k => (g k : FunctionFieldAlgebraicClosure s))) ≤
      rootDegreeBound b := by
    haveI := hClosure20
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (hIneq.trans (pow_le_rootDegreeBound b))
    rintro _ ⟨k, rfl⟩
    exact hGMem11 k
  have hGSize3 : ∀ k, HasComplexGrowthBound N (rootDegreeBound b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact integral_size_mono hH hN hZetaProperty (by have := quadratic_le_rootDegreeBound b; omega)
    · exact integral_size_mono hH hN (hyHeight i) (quadratic_le_rootDegreeBound b)
  obtain ⟨Θ, hThetaSpec13, hThetaSize2, hThetaEval2⟩ := hDetermined2 (partialSum2 G₁) (cumulativeSum_monotone G₁)
    (le_partial_sum G₁) N (rootDegreeBound b) s (d + 1) g hN
    (by have := quadratic_le_rootDegreeBound b; nlinarith) hGSize3 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨integral_size_mono hH hN hThetaSpec13 ((Nat.le_add_right _ _).trans (hG b)), hThetaSize2.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.leadingBound.1, S.leadingBound.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := quadratic_le_rootDegreeBound b; nlinarith : b ≤ rootDegreeBound b).trans hbG))⟩
            y := y
            hy := fun i => ⟨hThetaEval2 i.succ, integral_size_mono hH hN (hyHeight i) ((quadratic_le_rootDegreeBound b).trans hbG),
              hChart2 i⟩
            ζ := ζ
            hζ := ⟨hThetaEval2 0, hZetaPow, by rw [hZetaEq3]; exact Complex.isPrimitiveRoot_exp _ hnNonneg⟩
            coords := exists_poly_coord_of_roots S w y hEvalY }⟩

end ArithmeticCore.UniformSelection.PolyNorms.FactorizationLift
