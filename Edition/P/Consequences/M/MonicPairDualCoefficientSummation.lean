/- Reading edition
Combines a monic pair relation and dual realization with matrix support identities to sum
weighted auxiliary evaluations to the negative base evaluation.
-/

module
public import P.Consequences.P.ParameterizedMatrixOptimizationWeights
public import P.Consequences.W.WeightedFourierCoefficientCancellationPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {liftO hMinpolyEval : ℕ → ℝ} {q : ℚ}

lemma det_representative_ne_zero (t : ZMod p) : diagonalWithDet t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [diagonalWithDet] at this

private lemma det_diag_t_one (t : ZMod p) : (diagonalWithDet t).det = t := by
  simp [diagonalWithDet, Matrix.det_fin_two]

private lemma trace_pairing_smul_diag_t_one (k t : ZMod p) : traceAdjugatePairing (k • diagonalWithDet t)
    (diagonalWithDet t) = 2 * k * t := by
  rw [traceAdjugatePairing, Matrix.trace_fin_two]
  simp [diagonalWithDet, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma trace_pairing_ne_zero_of_smul_diag (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • diagonalWithDet t) :
    traceAdjugatePairing X (diagonalWithDet t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [trace_pairing_smul_diag_t_one]
  exact mul_ne_zero (mul_ne_zero h2 hKNeZero) ht

private lemma smul_eq_zero_of_det_smul_diag_eq_zero {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • diagonalWithDet t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, det_diag_t_one, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma aux_degree_eq_of_div_three {i n : ℕ} (h : i / 3 = n) : optDegree i = n + 1 := by
  unfold optDegree
  omega

private lemma mod_three_eq_of_satisfies_opt (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : SlotMatrixCondition (diagonalWithDet t) i X)
    (hj : SlotMatrixCondition (diagonalWithDet t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨hCases3, hX, hXAux2⟩ | ⟨hCases3, hX, hk⟩ | ⟨hCases3, hX⟩ <;>
  rcases hj with ⟨hTripleBound3, hY, hFrobLe⟩ | ⟨hTripleBound3, hY, hk'⟩ | ⟨hTripleBound3, hY⟩ <;>
  first
  | omega
  | exact absurd hXAux2 (trace_pairing_ne_zero_of_smul_diag hp ht hX hk')
  | exact absurd hFrobLe (trace_pairing_ne_zero_of_smul_diag hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma extended_weight_eq_aux_of_opt (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : SlotMatrixCondition (diagonalWithDet t) i X) :
    orthogonalAndScalarWeight liftO hMinpolyEval (diagonalWithDet t) X (optDegree i) = combinedResidueWeight liftO hMinpolyEval i := by
  obtain ⟨-, h⟩ := h
  unfold orthogonalAndScalarWeight combinedResidueWeight
  rcases h with ⟨hi, hX, hXAux2⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • diagonalWithDet t := fun hk => trace_pairing_ne_zero_of_smul_diag hp ht hX hk hXAux2
    rw [ite_eq_left hXAux2, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (trace_pairing_ne_zero_of_smul_diag hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • diagonalWithDet t :=
      ⟨0, (zero_smul _ _).symm⟩
    have hXAux2 : traceAdjugatePairing (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (diagonalWithDet t) = 0 := by simp [traceAdjugatePairing]
    rw [ite_eq_left hXAux2, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma dual_single_eq_zero_of_det_ne {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  hLamBound _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem has_sum_quotient_functional_weights (hp : p ≠ 2)
    (hDual : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrixPrincipalPartSpan p ⊔
        matrixIndexRelationSpan p, lam P = 0) →
      ∃ G, IsDualWeightTwoMatrixForm G (dualCoeff lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : IsOrthogonalToDualForms (diagonalWithDet t) liftO hMinpolyEval) (hO : liftO 0 =
        1) (hq : hMinpolyEval 0 = q)
    (f : Module.Dual ℚ (MatrixPrincipalPartQuotient p)) :
    HasSum (fun i => combinedResidueWeight liftO hMinpolyEval i *
        (f (Submodule.Quotient.mk (optMatrixSum (diagonalWithDet t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (singularOrthogonalVector q (diagonalWithDet t))) : ℝ)) := by
  classical
  obtain ⟨lam, hLamEq2⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p).mkQ, fun _ => rfl⟩
  have hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0 := fun P hP => by
    rw [hLamEq2, (Submodule.Quotient.mk_eq_zero (matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := hDual lam hLamBound
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun measurableSpace2 =>
    orthogonalAndScalarWeight liftO hMinpolyEval (diagonalWithDet t) measurableSpace2.2 measurableSpace2.1 *
        (lam (Finsupp.single measurableSpace2 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext measurableSpace2
      simp [a, dualCoeff]
  have hb : HasSum (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if measurableSpace2.1 =
      0 then a measurableSpace2 else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if measurableSpace2.1 =
        0 then a measurableSpace2 else 0)
        (∑ measurableSpace2 ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if measurableSpace2.1 = 0 then a measurableSpace2 else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun measurableSpace2 hIff => ?_
      obtain ⟨m, X⟩ := measurableSpace2
      have hm : m ≠ 0 := by
        rintro rfl
        simp at hIff
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if measurableSpace2.1 =
      0 then 0 else a measurableSpace2)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext measurableSpace2
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | SlotMatrixCondition (diagonalWithDet t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (optDegree q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := mod_three_eq_of_satisfies_opt hp ht hi hj
    unfold optDegree at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if measurableSpace2.1 = 0 then 0 else a measurableSpace2) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra hNonzero
    apply hx
    have hDetAux4 : X.det = (m : ZMod p) := by
      by_contra hd
      apply hNonzero
      simp [a, dual_single_eq_zero_of_det_ne hLamBound (Ne.symm hd)]
    have hw : traceAdjugatePairing X (diagonalWithDet t) = 0 ∨ ∃ k : ZMod p, X = k • diagonalWithDet t := by
      by_contra hw
      rw [not_or] at hw
      apply hNonzero
      simp only [a, orthogonalAndScalarWeight, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, optDegree (3 * n + s) = n + 1 := fun s hs =>
      aux_degree_eq_of_div_three (by omega)
    by_cases hXZero : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), hDetAux4], Or.inr (Or.inr ⟨by omega, hXZero⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with hXAux2 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), hDetAux4], Or.inl ⟨by omega, hXZero, hXAux2⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), hDetAux4], Or.inr (Or.inl ⟨by omega, hXZero, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if measurableSpace2.1 = 0 then 0 else a measurableSpace2) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have hFiberSum := hc.prod_fiberwise fun i => hasSum_fintype _
  convert hFiberSum using 1
  · funext i
    rw [← hLamEq2]
    simp only [optMatrixSum, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [optDegree] at hm
    · simp only [a]
      rw [extended_weight_eq_aux_of_opt hp ht hX]
    · rfl
  · rw [← hLamEq2, zero_sub, neg_inj]
    simp only [singularOrthogonalVector, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • diagonalWithDet t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [smul_eq_zero_of_det_smul_diag_eq_zero ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [orthogonalAndScalarWeight, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        dual_single_eq_zero_of_det_ne hLamBound (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end ArithmeticResults
