/- Reading edition
Proves homogeneous scaling of evaluations and expands a twisted combination of partial
derivatives, then finds a small integer parameter, at most 2N³, making the combination
nonzero on the curve above discriminant zeros.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions
import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_binary_smul_of_homogeneous {K : Type} [Field K] {n : ℕ} {P : BinaryPolynomial K}
    (hP : P.IsHomogeneous n)
    (c x z : K) : MvPolynomial.eval ![c * x, c * z] P = c ^ n * MvPolynomial.eval ![x, z] P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := exponent_sum_eq_degree hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← h, pow_add]
  ring

private theorem eval_ternary_smul_of_homogeneous {K : Type} [Field K] {n : ℕ} {H : (BinaryPolynomial K)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    evalTernary H (c * x) (c * y) (c * z) = c ^ n * evalTernary H x y z := by
  have hd : H.natDegree < n + 1 := Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hz)
  unfold evalTernary
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Polynomial.eval₂_eq_sum_range' _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [eval_binary_smul_of_homogeneous (hH i), mul_pow,
    show c ^ n = c ^ (n - i) * c ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

private theorem value_lift_homogeneous_scale {K : Type} [Field K] [Algebra F K] {n : ℕ} {H : (BinaryPolynomial F)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    evalTernary (lift K H) (c * x) (c * y) (c * z) = c ^ n * evalTernary (lift K H) x y z :=
  eval_ternary_smul_of_homogeneous (fun i => by rw [lift, Polynomial.coeff_map]; exact (hH i).map _)
    (fun i hi => by rw [lift, Polynomial.coeff_map, hz i hi, map_zero]) c x y z

private theorem value_lift_twisted_combination (K : Type) [Field K] [Algebra F K] (G : (BinaryPolynomial F)[X]) (α β : F)
    (lam : BinaryPolynomial F)
    (x y z : K) :
    evalTernary (lift K (weightedDirectionalDerivative G α β lam)) x y z = algebraMap F K α * evalTernary
        (lift K (coefficientPartialDerivative 0 G)) x y z +
      algebraMap F K β * evalTernary (lift K (coefficientPartialDerivative 1 G)) x y z +
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F K) lam) * evalTernary
          (lift K (derivative G)) x y z := by
  simp only [evalTernary, lift, weightedDirectionalDerivative, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem eval_dehomogenize2 {K : Type} [Field K] (P : BinaryPolynomial K) (t : K) :
    (dehomogenize P).eval t = MvPolynomial.eval ![1, t] P := by
  have h : (Polynomial.evalRingHom t).comp dehomogenize = MvPolynomial.eval ![1, t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun h P

private theorem degree_product_le_two_mul_cube (N : ℕ) : (N * (1 * (N - 1)) + 1) * (N * 2) ≤ 2 * N ^ 3 := by
  rcases N with _ | M
  · simp
  · simp only [one_mul, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le M]

theorem exists_nonvanishing_direction_at_branch_points [CharZero F] {N : ℕ} {G : (BinaryPolynomial F)[X]} (hF : WeightedMonicForm 1 N G)
    (hΔ : normInAdjoinRoot G (derivative G) ≠ 0)
    (hNonsingular : ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      evalTernary (lift _ (coefficientPartialDerivative 0 G)) x y z ≠ 0 ∨
          evalTernary (lift _ (coefficientPartialDerivative 1 G)) x y z ≠ 0 ∨
        evalTernary (lift _ (derivative G)) x y z ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) (normInAdjoinRoot G (derivative G))) = 0 →
      evalTernary (lift _ G) x y z = 0 → evalTernary (lift _ (weightedDirectionalDerivative G 1 j (MvPolynomial.C ((j : F) ^ 2)))) x y z
          ≠ 0 := by
  classical
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
      (algebraMap F _).injective
  have hMapAux : (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (normInAdjoinRoot G (derivative G))).IsHomogeneous
      (N * (1 * (N - 1))) := (Curves2.discriminant_isHomogeneous hF).map _
  have hMappedResultantNeZero : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (normInAdjoinRoot G (derivative G)) ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
    rw [map_zero]
    exact h
  obtain ⟨p, hp⟩ : ∃ p : (AlgebraicClosure F)[X],
      p = dehomogenize (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
          (normInAdjoinRoot G (derivative G))) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h
    refine hMappedResultantNeZero (eq_of_dehomogenize_eq2 hMapAux (MvPolynomial.isHomogeneous_zero _ _ _) ?_)
    rw [← hp, h, map_zero]
  have hT : p.roots.toFinset.card ≤ N * (1 * (N - 1)) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (hp ▸ (nat_degree_dehomogenize_le_total_degree _).trans (hMapAux.totalDegree hMappedResultantNeZero).le))
  obtain ⟨B, hB⟩ : ∃ B : Finset (AlgebraicClosure F × AlgebraicClosure F),
      B = insert (0, 1) (p.roots.toFinset.image fun t => (1, t)) := ⟨_, rfl⟩
  have hBc : B.card ≤ N * (1 * (N - 1)) + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hT) 1)
  have hLiftMonic : (lift (AlgebraicClosure F) G).Monic := hF.monic.map _
  obtain ⟨pairSet, hPairSetDef⟩ : ∃ pairSet : AlgebraicClosure F × AlgebraicClosure F → Finset (AlgebraicClosure F),
      ∀ b, pairSet b = ((lift (AlgebraicClosure F) G).map
          (MvPolynomial.eval ![b.1, b.2])).roots.toFinset :=
    ⟨_, fun _ => rfl⟩
  have hPairSetCard : ∀ b, (pairSet b).card ≤ N := fun b => by
    rw [hPairSetDef]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq ?_))
    rw [hLiftMonic.natDegree_map, lift, hF.monic.natDegree_map, hF.deg]
  obtain ⟨Q, hQ⟩ : ∃ Q : AlgebraicClosure F × AlgebraicClosure F → AlgebraicClosure F →
      (AlgebraicClosure F)[X],
      ∀ b y, Q b y = C (evalTernary (lift _ (derivative G)) b.1 y b.2) * X ^ 2 +
        C (evalTernary (lift _ (coefficientPartialDerivative 1 G)) b.1 y b.2) * X + C (evalTernary (lift _
            (coefficientPartialDerivative 0 G)) b.1 y b.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, hJDef⟩ : ∃ J : Finset (AlgebraicClosure F),
      J = B.biUnion fun b => (pairSet b).biUnion fun y => (Q b y).roots.toFinset := ⟨_, rfl⟩
  have hJCardBound : J.card ≤ B.card * (N * 2) := by
    rw [hJDef]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * 2) fun b _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_
    · rw [hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 (hPairSetCard b)
  have hlt : J.card < ((Finset.range (2 * N ^ 3 + 1)).image fun j : ℕ =>
      (j : AlgebraicClosure F)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (hJCardBound.trans ((Nat.mul_le_mul_right _ hBc).trans (degree_product_le_two_mul_cube N)))
  obtain ⟨e, he, hENotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun x y z hxz hYz hG hf => hENotMem ?_⟩
  obtain ⟨c, hc, hb⟩ : ∃ c : AlgebraicClosure F, c ≠ 0 ∧ (c * x, c * z) ∈ B := by
    rw [hB]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := hxz.resolve_left (not_not.2 hx)
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      rw [hx, mul_zero, inv_mul_cancel₀ hz]
      exact Finset.mem_insert_self _ _
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [inv_mul_cancel₀ hx]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x⁻¹ * z, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp, eval_dehomogenize2]
      have h := eval_binary_smul_of_homogeneous hMapAux x⁻¹ x z
      rw [inv_mul_cancel₀ hx, hYz, mul_zero] at h
      exact h
  have hCoeffHomogeneous2 : ∀ i, (G.coeff i).IsHomogeneous (N - i) := fun i => by
    by_cases hi : i ≤ N
    · have h := hF.hom i hi
      rwa [one_mul] at h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have hCoeffZeroAbove : ∀ i, N < i → G.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hi)
  have hTransformedCoeffHom : ∀ i, ((weightedDirectionalDerivative G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i).IsHomogeneous
      (N - 1 - i) :=
    fun i => by
      have h := Curves2.directional_derivative_coeff_hom ⟨hF.monic, hF.deg, hF.hom⟩ le_rfl
        (MvPolynomial.isHomogeneous_C (Fin 2) ((j : F) ^ 2)) 1 (j : F) i
      rwa [show N - 1 - i = 1 * N - 1 - 1 * i by omega]
  have hfz : ∀ i, N - 1 < i → (weightedDirectionalDerivative G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i = 0 :=
      fun i hi => by
    exact Curves2.directional_derivative_coeff_zero ⟨hF.monic, hF.deg, hF.hom⟩ (by omega)
  have hScaledEvalZero : evalTernary (lift _ G) (c * x) (c * y) (c * z) = 0 := by
    rw [value_lift_homogeneous_scale hCoeffHomogeneous2 hCoeffZeroAbove, hG, mul_zero]
  have hfb := value_lift_homogeneous_scale (K := AlgebraicClosure F) hTransformedCoeffHom hfz c x y z
  rw [hf, mul_zero, value_lift_twisted_combination] at hfb
  simp only [map_one, map_natCast, map_pow, one_mul] at hfb
  have hScaledCoordsNonzero : c * x ≠ 0 ∨ c * y ≠ 0 ∨ c * z ≠ 0 := by
    rcases hxz with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inr (mul_ne_zero hc h))
  have hScaledQNeZero : Q (c * x, c * z) (c * y) ≠ 0 := by
    intro h0
    rw [hQ] at h0
    rcases hNonsingular _ _ _ hScaledCoordsNonzero with h | h | h
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 0) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 1) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 2) h0
  have hy : c * y ∈ pairSet (c * x, c * z) := by
    rw [hPairSetDef, Multiset.mem_toFinset, mem_roots ((hLiftMonic.map _).ne_zero), IsRoot.def,
        Polynomial.eval_map]
    exact hScaledEvalZero
  have hJRoot : (Q (c * x, c * z) (c * y)).IsRoot (j : AlgebraicClosure F) := by
    rw [hQ, IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hfb
  rw [hJDef]
  exact Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_biUnion.2
      ⟨_, hy, Multiset.mem_toFinset.2 ((mem_roots hScaledQNeZero).2 hJRoot)⟩⟩

end ArithBounds.EffectiveMordell2.PlaneCurveChart
