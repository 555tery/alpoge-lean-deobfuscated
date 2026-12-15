/- Reading edition
Proves recursion, monotonicity and growth facts for iterated exponentials, degree bounds
for adjoined algebraic elements, monic polynomial coefficient identities, and closure of
integral size bounds under sums, products, casts and variables.
-/

module
public import P.Arithmetic.G.GrowthStageImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.ExplicitInequalities2
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms Polynomial IntermediateField Module

namespace FactorizationProof

theorem iterated_exp_succ (k b : ℕ) : iteratedExp (k + 1) b = 2 ^ iteratedExp k b := by
  rw [iteratedExp, iteratedExp, Function.iterate_succ_apply']

theorem iterated_exp_zero (b : ℕ) : iteratedExp 0 b = b + 1 := rfl

theorem iterated_exp_monotone (k : ℕ) : Monotone (iteratedExp k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem four_sq_le_iterated_exp_two (b : ℕ) : 4 * (b + 1) ^ 2 ≤ iteratedExp 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ iteratedExp 2 b := by
    rw [iterated_exp_succ, iterated_exp_succ, iterated_exp_zero]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem pow_le_iterated_exp_four (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ iteratedExp 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ iteratedExp 2 b := le_trans (by simp only [e]; nlinarith) (four_sq_le_iterated_exp_two b)
  have h1 : b * e ≤ iteratedExp 3 b := by
    rw [iterated_exp_succ]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [iterated_exp_succ]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem le_iterated_exp_five_sub_one {x b : ℕ} (h : x ≤ iteratedExp 4 b) : x ≤ iteratedExp 5 b - 1 := by
  have : iteratedExp 4 b < iteratedExp 5 b := by rw [iterated_exp_succ]; exact Nat.lt_two_pow_self
  omega

theorem exp_tower3_of_iterated_exp_five (b : ℕ) : expTower3 (iteratedExp 5 b - 1) = expTower8 b := by
  have : 0 < iteratedExp 5 b := by rw [iterated_exp_succ]; positivity
  rw [expTower3, expTower8, show iteratedExp 3 (iteratedExp 5 b - 1) = (fun x => 2 ^ x)^[3] (iteratedExp 5 b) by
    rw [iteratedExp, Nat.sub_add_cancel this], iteratedExp, iteratedExp, ← Function.iterate_add_apply]

theorem finrank_adjoin_le_prod_minpoly {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem minpoly_nat_degree_le_finrank_mul_nat_degree {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem map_charpoly_lmul_eq_prod_embeddings {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem le_iterated_exp (k x : ℕ) : x ≤ iteratedExp k x := by
  induction k with
  | zero => rw [iterated_exp_zero]; omega
  | succ k ih => rw [iterated_exp_succ]; exact ih.trans Nat.lt_two_pow_self.le

theorem coeff_monic_sum_form {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem monic_sum_form {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem prod_scaled_roots_coeffs {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (hRoot19 : ComplexGrowthBoundProperties) (hX : 2 ≤ X)
include hRoot19 hX

theorem complex_growth_bound_mono {s a b : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (hab : a ≤ b) : HasComplexGrowthBound X b y :=
  (hRoot19 s X a b y 0 hX).1 h hab

theorem integral_size_sub {s a b : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') :
    HasComplexGrowthBound X (max a b + 1) (y + y') :=
  (hRoot19 s X a b y y' hX).2.2.1 h h'

theorem integral_size_mul {s a b : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') : HasComplexGrowthBound X (a + b) (y * y') :=
  (hRoot19 s X a b y y' hX).2.2.2.1 h h'

theorem integral_size_intCast {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : HasComplexGrowthBound X b (n : IntegralFunctionRing s) := by
  have hS : Small2 X b (MvPolynomial.C n : IntegerPolynomialRing s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [coeffNatAbsSum5, h0]
    · rw [coeffNatAbsSum5, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (hRoot19 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem integral_size_var {s : ℕ} (j : Fin s) : HasComplexGrowthBound X 1 (integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) := by
  have hS : Small2 X 1 (MvPolynomial.X j : IntegerPolynomialRing s) := by
    refine ⟨by simp, ?_⟩
    simp [coeffNatAbsSum5, MvPolynomial.support_X]
    omega
  exact (hRoot19 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem integral_size_sum {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → IntegralFunctionRing s) (h : ∀ k ∈ u, HasComplexGrowthBound X a (f k)) :
    HasComplexGrowthBound X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using integral_size_intCast hRoot19 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine complex_growth_bound_mono hRoot19 hX (integral_size_sub hRoot19 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem exists_root_lift_of_monic (closureRoot : MonicFactorizationLifting) {s : ℕ} (q : Polynomial (IntegralFunctionRing s)) (χ : IntegralFunctionRing s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := closureRoot s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem iterated_exp_le_add (k j b : ℕ) : iteratedExp k b ≤ iteratedExp (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, iterated_exp_succ]; exact Nat.lt_two_pow_self.le)

theorem int_cast_ne_zero_closure {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : FunctionFieldAlgebraicClosure s) ≠ 0 := by
  have h : (n : FunctionFieldAlgebraicClosure s) = algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem quadratic_aux_bounds (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end FactorizationProof

open FactorizationProof

theorem factorization_statement_holds : FactorizationFromLemmas := by
  intro hCP hRoot19 hEntropyBound closureRoot hPBound G _ hGLe N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.leadingBound.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * lmulCharpolyCoeffs d x₀ l with hw
  obtain ⟨χ, hχ⟩ := hCP s (fun j => (S.leftCoordinateMap j : ℂ))
  have hChiComp : χ.comp integralClosureInclusion = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.leftCoordinateMap).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : IntegralFunctionRing s, ((S.eqn i).map integralClosureInclusion).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine exists_root_lift_of_monic closureRoot _ χ ((S.entries2 i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.entries2 i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, hChiComp, IsRoot, eval_map]
    exact h0
  choose t' hRoot11 hSizeI using hlift
  have hSizeT : ∀ i, HasComplexGrowthBound N (b + 1) (t' i) := fun i =>
    hEntropyBound N b s _ _ hX ((S.entries2 i).1.map _)
      (fun k => by rw [coeff_map]; exact (hRoot19 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.entries2 i).2.1.2 k)) (hRoot11 i)
  set v : Fin s ⊕ Fin r → IntegralFunctionRing s := Sum.elim (fun j => (g₀ : IntegralFunctionRing s) * integralClosureInclusion (MvPolynomial.X j)) t' with hWitness
  have hChiV : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [hWitness, hχ, hw, SumProductState.leftCoordinateMap]
    · exact hSizeI i
  have hSizeV : ∀ k, HasComplexGrowthBound N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [hWitness] using integral_size_mul hRoot19 hX (integral_size_intCast hRoot19 hX (s := s) (b := b) g₀ S.leadingBound.2) (integral_size_var hRoot19 hX j)
    · exact hSizeT i
  set A : Fin d → IntegralFunctionRing s := fun l => ∑ k, (S.right l k : IntegralFunctionRing s) * v k with hA
  have hCharEval : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * lmulCharpolyCoeffs d x₀ l) := by
    intro l
    have hRightLeft : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * lmulCharpolyCoeffs d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * lmulCharpolyCoeffs d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * lmulCharpolyCoeffs d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * lmulCharpolyCoeffs d x₀ l := by simp [hRightLeft]
    rw [← key]
    simp [hA, hChiV]
  have hSizeA2 : ∀ l, HasComplexGrowthBound N (3 * b + 1) (A l) := by
    intro l
    have h := integral_size_sum hRoot19 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : IntegralFunctionRing s) * v k) fun k _ =>
      integral_size_mul hRoot19 hX (integral_size_intCast hRoot19 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (hSizeV k)
    refine complex_growth_bound_mono hRoot19 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → IntegralFunctionRing s := fun l => if h : l < d then (g₀ : IntegralFunctionRing s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with hLeading
  set q : Polynomial (IntegralFunctionRing s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with hqDef
  have hq : q.Monic := monic_sum_form d cN
  have hSizeCN : ∀ l, HasComplexGrowthBound N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have hPowIntegral : HasComplexGrowthBound N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : IntegralFunctionRing s) := by
        refine integral_size_intCast hRoot19 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.leadingBound.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := integral_size_mul hRoot19 hX hPowIntegral (hSizeA2 ⟨l, hl⟩)
      simp only [hLeading, hl, ↓reduceDIte]
      push_cast at h
      exact complex_growth_bound_mono hRoot19 hX h (by omega)
    · simp only [hLeading, hl, ↓reduceDIte]
      simpa using integral_size_intCast hRoot19 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have hSizeCoeff : ∀ k, HasComplexGrowthBound N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [hqDef, coeff_monic_sum_form]
    have h1 : HasComplexGrowthBound N (b * b + 3 * b + 1) (if k = d then (1 : IntegralFunctionRing s) else 0) := by
      split_ifs
      · simpa using integral_size_intCast hRoot19 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using integral_size_intCast hRoot19 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : HasComplexGrowthBound N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact hSizeCN k
      · simpa using integral_size_intCast hRoot19 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using integral_size_sub hRoot19 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with hPDef4
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have hProdExpand : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← map_charpoly_lmul_eq_prod_embeddings x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have hMapChi : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [prod_scaled_roots_coeffs (Int.cast_ne_zero.2 hg0) _ _ hProdExpand, hqDef]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [hLeading, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, hCharEval]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [lmulCharpolyCoeffs, hPDef4]
    ring
  obtain ⟨y, hEvalY, hYSpec⟩ := closureRoot s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq hMapChi
  have hRoots : ∀ i, q.IsRoot (y i) := fun i => by
    rw [hEvalY, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hSizeY : ∀ i, HasComplexGrowthBound N (b * b + 3 * b + 3) (y i) := fun i => hEntropyBound N _ s q (y i) hX hq hSizeCoeff (hRoots i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, hZetaRoot, hZetaSpec⟩ := exists_root_lift_of_monic closureRoot (X ^ d.factorial - C (1 : IntegralFunctionRing s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have hZetaPow : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using hZetaRoot
  have hSizeZeta2 : HasComplexGrowthBound N 2 ζ := by
    refine hEntropyBound N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) hZetaRoot
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → HasComplexGrowthBound N 0 (if p then (1 : IntegralFunctionRing s) else 0) := by
      intro p _
      split_ifs
      · simpa using integral_size_intCast hRoot19 hX (s := s) (b := 0) 1 (by simp)
      · simpa using integral_size_intCast hRoot19 hX (s := s) (b := 0) 0 (by simp)
    have h1 := integral_size_sub hRoot19 hX (h0 (k = d.factorial)) ((hRoot19 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := RationalFunctionField4 s
  have hint : ∀ z : IntegralFunctionRing s, IsIntegral K (z : FunctionFieldAlgebraicClosure s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : FunctionFieldAlgebraicClosure s) : Finset _) : Set (FunctionFieldAlgebraicClosure s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have hDegT : ∀ i, (minpoly K (t' i : FunctionFieldAlgebraicClosure s)).natDegree ≤ b := by
    intro i
    have hm := (S.entries2 i).1.map (algebraMap (IntegerPolynomialRing s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.entries2 i).2.1.1)
    have h := hRoot11 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : FunctionFieldAlgebraicClosure s) = (IntegralFunctionRing s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have hRankLe : finrank K E ≤ b ^ b := by
    refine (finrank_adjoin_le_prod_minpoly _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hDegT i
  set R : Subring (IntegralFunctionRing s) := E.toSubalgebra.toSubring.comap (IntegralFunctionRing s).val.toRingHom
  have hMemR : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ E
      rw [show ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
        algebraMap K (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (IntegerPolynomialRing s) K (FunctionFieldAlgebraicClosure s) _)]
      exact E.algebraMap_mem _
    · show (t' i : FunctionFieldAlgebraicClosure s) ∈ E
      exact subset_adjoin K _ (by simp)
  have hCNMem : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [hLeading, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (hMemR k))
    · simp only [hLeading, hl, ↓reduceDIte]
      exact R.zero_mem
  have hDegY2 : ∀ i, (minpoly K (y i : FunctionFieldAlgebraicClosure s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)) ∈ lifts (algebraMap E (FunctionFieldAlgebraicClosure s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, hqDef, coeff_monic_sum_form]
      have hmem : (if n = d then (1 : IntegralFunctionRing s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, hCNMem n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, hLifts, hpdeg, hMonicP⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have hqDeg : q.natDegree = d := by
      rw [hEvalY, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : FunctionFieldAlgebraicClosure s) p = 0 := by
      rw [aeval_def, ← eval_map, hLifts, eval_map,
        show (y i : FunctionFieldAlgebraicClosure s) = algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) (y i) from rfl, eval₂_at_apply, (hRoots i).eq_zero,
        map_zero]
    refine (minpoly_nat_degree_le_finrank_mul_nat_degree E hMonicP.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), hqDeg]
    exact Nat.mul_le_mul hRankLe hdb
  have hDegZeta : (minpoly K (ζ : FunctionFieldAlgebraicClosure s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : FunctionFieldAlgebraicClosure s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, hZetaPow]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set rootTuple : Fin (d + 1) → IntegralFunctionRing s := Fin.snoc (α := fun _ => IntegralFunctionRing s) y ζ with hSnoc
  have hDegGauss : ∀ k, (minpoly K (rootTuple k : FunctionFieldAlgebraicClosure s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [hSnoc, Fin.snoc_last]; exact hDegZeta.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [hSnoc, Fin.snoc_castSucc]; exact (hDegY2 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := iteratedExp 5 b - 1 with hb'
  have hMono : iteratedExp 2 b ≤ iteratedExp 4 b := iterated_exp_le_add 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := le_iterated_exp_five_sub_one ((four_sq_le_iterated_exp_two b).trans hMono)
  obtain ⟨bound, hBoundSpec⟩ := quadratic_aux_bounds b
  have hrank : finrank K (adjoin K (Set.range fun k => (rootTuple k : FunctionFieldAlgebraicClosure s))) ≤ b' := by
    have hT : Set.range (fun k => (rootTuple k : FunctionFieldAlgebraicClosure s)) = ↑(Finset.univ.image fun k => (rootTuple k : FunctionFieldAlgebraicClosure s)) := by simp
    rw [hT]
    refine (finrank_adjoin_le_prod_minpoly _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hDegGauss i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (rootTuple k : FunctionFieldAlgebraicClosure s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine le_iterated_exp_five_sub_one (le_trans ?_ (pow_le_iterated_exp_four b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, hThetaSpec7, hThetaSpec, hThetaBound⟩ := hPBound expTower3 (iterated_exp_monotone 3) (fun _ => le_rfl) N b' s (d + 1) rootTuple hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [hSnoc, Fin.snoc_last]; exact complex_growth_bound_mono hRoot19 hX hSizeZeta2 (by omega)
      | cast i => simp only [hSnoc, Fin.snoc_castSucc]; exact complex_growth_bound_mono hRoot19 hX (hSizeY i) (by omega)) hrank
  rw [exp_tower3_of_iterated_exp_five] at hThetaSpec7
  have hBPrimeLe2 : b' ≤ G b := (Nat.sub_le _ _).trans ((iterated_exp_le_add 5 3 b).trans (hGLe b))
  have hbG : b ≤ G b := le_trans (by omega) hBPrimeLe2
  refine ⟨⟨Θ, ⟨complex_growth_bound_mono hRoot19 hX hThetaSpec7 (hGLe b), hThetaSpec.trans hBPrimeLe2⟩, χ, hχ, g₀,
    ⟨hg0, S.leadingBound.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := hThetaBound (Fin.castSucc i); simp only [hSnoc, Fin.snoc_castSucc] at h; exact h, complex_growth_bound_mono hRoot19 hX (hSizeY i) (by omega), hYSpec i⟩,
    ζ, ⟨by have h := hThetaBound (Fin.last d); simp only [hSnoc, Fin.snoc_last] at h; exact h, hZetaPow, by rw [hZetaSpec]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s) with hι
  have hg0NeZero : ((g₀ : ℤ) : FunctionFieldAlgebraicClosure s) ≠ 0 := int_cast_ne_zero_closure hg0
  have hProdIota : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) hEvalY
    rw [hqDef] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → FunctionFieldAlgebraicClosure s := fun i => ((g₀ : ℤ) : FunctionFieldAlgebraicClosure s)⁻¹ * ι (y i) with hxDef3
  have hx := prod_scaled_roots_coeffs (inv_ne_zero hg0NeZero) (fun i => ι (y i)) (fun l => ι (cN l)) hProdIota
  have hCoeffEq : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : FunctionFieldAlgebraicClosure s) := by
    intro l
    rw [hx, coeff_monic_sum_form]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, hLeading, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ hg0NeZero, one_pow, one_mul]
  have hCoeffFormula : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hSumLeft : ∑ l, (S.left (.inl j) l : FunctionFieldAlgebraicClosure s) * ι (A l) = (g₀ : FunctionFieldAlgebraicClosure s) * ι (integralClosureInclusion (MvPolynomial.X j)) := by
    have hLeftRight : ∀ k, ∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : IntegralFunctionRing s) * A l = (g₀ : IntegralFunctionRing s) * integralClosureInclusion (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hLeftRight]
      simp [hWitness]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have hDivEq4 : (fun i => (y i : FunctionFieldAlgebraicClosure s) / (g₀ : FunctionFieldAlgebraicClosure s)) = x := funext fun i => by
    simp [hxDef3, hι, div_eq_inv_mul]
  rw [hDivEq4]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : FunctionFieldAlgebraicClosure s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : FunctionFieldAlgebraicClosure s) * (ι (A l) / (g₀ : FunctionFieldAlgebraicClosure s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← hCoeffFormula, hCoeffEq]
    _ = (integralClosureInclusion (MvPolynomial.X j) : FunctionFieldAlgebraicClosure s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hSumLeft, mul_div_cancel_left₀ _ hg0NeZero]
        rfl

end ArithmeticCore.UniformSelection.ExplicitInequalities2
