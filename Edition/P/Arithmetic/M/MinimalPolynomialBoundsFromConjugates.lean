/- Reading edition
Factors a minimal polynomial into linear factors indexed by conjugates and combines
coefficient and sum estimates to derive bounds from integral size closure hypotheses.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open Polynomial

theorem norm_coeff_prod_linear_factors_le (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (hDataZ : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => hDataZ z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := hDataZ a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have hCardLeM : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem norm_multiset_sum_le_card_mul (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem nat_cast_le_pow_of_two_le {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem two_pow_mul_pow_le_pow {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem Polynomial2.next_coeff_map_of_monic {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem exists_aut_of_minpoly_root {y a : FunctionFieldAlgebraicClosure s} (hy : IsIntegral (IntegerPolynomialRing s) y)
    (ha : aeval a (minpoly (IntegerPolynomialRing s) y) = 0) : ∃ φ : FunctionFieldAlgebraicClosure s ≃ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s, φ y = a := by
  have hIntegralFrac : IsIntegral (RationalFunctionField4 s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (RationalFunctionField4 s) hy
  have hMinpolyRoot3 : aeval a (minpoly (RationalFunctionField4 s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' hIntegralFrac.isAlgebraic hMinpolyRoot3

theorem exists_minpoly_factorization_by_conjugates (y : IntegralFunctionRing s) :
    ∃ Z : Multiset (IntegralFunctionRing s), (minpoly (IntegerPolynomialRing s) y).map integralClosureInclusion = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (IntegerPolynomialRing s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : FunctionFieldAlgebraicClosure s ≃ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s, φ (y : FunctionFieldAlgebraicClosure s) = (z : FunctionFieldAlgebraicClosure s) := by
  have hIntegralY : IsIntegral (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) := y.2
  have hqCoeff : minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) = minpoly (IntegerPolynomialRing s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s)).Monic := minpoly.monic hIntegralY
  set p := (minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s)).map (algebraMap (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)) with hpDef
  have hpPow : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpPow hcard
  have hMinpolyRoot3 : ∀ a ∈ p.roots, aeval a (minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, hpDef, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (IntegerPolynomialRing s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact hMinpolyRoot3 a ha⟩
  set Z : Multiset (IntegralFunctionRing s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : IntegralFunctionRing s) with hDataZ
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)) Subtype.val_injective
    have hL : ((minpoly (IntegerPolynomialRing s) y).map integralClosureInclusion).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hqCoeff]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [hDataZ, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [hDataZ, Multiset.card_map, Multiset.card_attach, hcard, hpDef, hqm.natDegree_map, hqCoeff]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (hDataZ ▸ hz)
    exact exists_aut_of_minpoly_root hIntegralY (hMinpolyRoot3 a ha)

end ArithmeticCore.UniformSelection.PolyNorms

open Polynomial IntermediateField ArithmeticCore.UniformSelection.PolyNorms in
theorem ArithmeticCore.UniformSelection.PolyNorms.height_bound_of_comparison_and_height_laws : ArithmeticCore.UniformSelection.PolyNorms.MinpolyBoundsOfGrowthBounds := by
  intro hBaseSpec hExtensionSpec rootParam b N s K _ y hy hX hN hH
  obtain ⟨Z, hZPow, hZc, hZSpec⟩ := exists_minpoly_factorization_by_conjugates y
  have hyI : IsIntegral (IntegerPolynomialRing s) y := integralClosure.isIntegral y
  have hIntegralY : IsIntegral (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) := y.2
  have hqm : (minpoly (IntegerPolynomialRing s) y).Monic := minpoly.monic hyI
  have hqCoeff : minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) = minpoly (IntegerPolynomialRing s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (RationalFunctionField4 s) (y : FunctionFieldAlgebraicClosure s) =
      (minpoly (IntegerPolynomialRing s) y).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s)) := by
    rw [← hqCoeff]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (RationalFunctionField4 s) hIntegralY
  have hK : minpoly (RationalFunctionField4 s) (⟨y, hy⟩ : K) = (minpoly (IntegerPolynomialRing s) y).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (FunctionFieldAlgebraicClosure s)).injective ⟨y, hy⟩).symm
  have hyIntegralInK : IsIntegral (RationalFunctionField4 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have hdeg : (minpoly (IntegerPolynomialRing s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := RationalFunctionField4 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have hZElements : ∀ z ∈ Z, HasComplexGrowthBound rootParam b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := hZSpec z hz
    have hint : IsIntegral (IntegerPolynomialRing s) (φ (y : FunctionFieldAlgebraicClosure s)) := by
      rw [hφ]
      exact z.2
    have h := (hBaseSpec s rootParam b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : FunctionFieldAlgebraicClosure s), hint⟩ : IntegralFunctionRing s) = z := Subtype.ext hφ
    rwa [e] at h
  have hMapEq12 : ∀ χ : IntegralFunctionRing s →+* ℂ,
      ((minpoly (IntegerPolynomialRing s) y).map integralClosureInclusion).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [hZPow, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ rootParam * r := fun r hr => by
    have : (2 : ℝ) ≤ rootParam := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : IntegralFunctionRing s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (integralClosureInclusion (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((rootParam : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact hZElements z hz χ r hr hχ
  have hcoeff : ∀ k, HasComplexGrowthBound rootParam (N * b + N) (integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← hMapEq12, coeff_map, coeff_map]
    rw [e]
    refine (norm_coeff_prod_linear_factors_le _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact two_pow_mul_pow_le_pow (hu r hr) b hdeg
  refine ⟨⟨hdeg.trans ?_, fun k => ?_⟩, hdeg, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (hExtensionSpec rootParam (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have hStepError := trace_eq_finrank_mul_minpoly_nextCoeff (RationalFunctionField4 s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K : IntegerPolynomialRing s) * -(minpoly (IntegerPolynomialRing s) y).nextCoeff, ?_, ?_⟩
    · rw [hStepError, hK, nextCoeff_map (IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ rootParam * r := by linarith [hu r hr]
      have hfd : Module.finrank (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (IntegerPolynomialRing s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank hyIntegralInK, hK, hqm.natDegree_map]
      have : Module.Free (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (RationalFunctionField4 s) (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (integralClosureInclusion (minpoly (IntegerPolynomialRing s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← Polynomial2.next_coeff_map_of_monic hqm, ← Polynomial2.next_coeff_map_of_monic (hqm.map _), hMapEq12,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := norm_multiset_sum_le_card_mul _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have hMulLe : Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (IntegerPolynomialRing s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have hDegreeBound9 : ((Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (IntegerPolynomialRing s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast hMulLe
      calc (Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (IntegerPolynomialRing s) y).natDegree * ((rootParam : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (RationalFunctionField4 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (IntegerPolynomialRing s) y).natDegree : ℝ)) *
            ((rootParam : ℝ) * r) ^ b := by ring
        _ ≤ N * ((rootParam : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right hDegreeBound9 (pow_nonneg hu0 _)
        _ ≤ ((rootParam : ℝ) * r) ^ N * ((rootParam : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_two_le (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((rootParam : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, HasComplexGrowthBound rootParam c (0 : IntegralFunctionRing s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have hdNonneg : 0 < (minpoly (IntegerPolynomialRing s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (IntegerPolynomialRing s) y).coeff 0, -aeval y (divX (minpoly (IntegerPolynomialRing s) y)), ?_, ?_,
        fun _ h => ?_,
        (hBaseSpec s rootParam (N * b + N) (2 * (N * b + N)) (integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (IntegerPolynomialRing s) y)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
            -aeval (y : FunctionFieldAlgebraicClosure s) (divX (minpoly (IntegerPolynomialRing s) y)) := by
          rw [show ((-aeval y (divX (minpoly (IntegerPolynomialRing s) y)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
            -((aeval y (divX (minpoly (IntegerPolynomialRing s) y)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) from rfl]
          congr 1
          exact (aeval_algHom_apply (IntegralFunctionRing s).val y _).symm
        have e2 : aeval (y : FunctionFieldAlgebraicClosure s) (divX (minpoly (IntegerPolynomialRing s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (IntegerPolynomialRing s) y)).map (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (IntegerPolynomialRing s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (IntegerPolynomialRing s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have hIntegralFrac : IsIntegral (RationalFunctionField4 s) (y : FunctionFieldAlgebraicClosure s) := hIntegralY.tower_top
        have hValNeZero : (y : FunctionFieldAlgebraicClosure s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero hIntegralFrac hValNeZero
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ rootParam * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (IntegerPolynomialRing s) y)) =
            ∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) y).natDegree, integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (IntegerPolynomialRing s) y)).natDegree < (minpoly (IntegerPolynomialRing s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) y).natDegree,
              χ (integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) y).natDegree,
              ‖χ (integralClosureInclusion ((minpoly (IntegerPolynomialRing s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) y).natDegree,
              ((rootParam : ℝ) * r) ^ (N * b + N) * ((rootParam : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((rootParam : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((rootParam : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((rootParam : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (IntegerPolynomialRing s) y).natDegree * (((rootParam : ℝ) * r) ^ (N * b + N) * ((rootParam : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((rootParam : ℝ) * r) ^ N * (((rootParam : ℝ) * r) ^ (N * b + N) * ((rootParam : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hdeg).trans (nat_cast_le_pow_of_two_le (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((rootParam : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
