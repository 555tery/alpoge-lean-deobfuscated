/- Reading edition
Uses two covering separating plane charts to generate high Riemann–Roch spaces by
homogeneous evaluations and decompose sections using two generators with complementary
divisor bounds.
-/

module
public import P.Arithmetic.C.CoveringSeparatingPlaneCharts

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {A : Divisor3 k L} {n : ℕ}

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem pow_mem_multiple_stage {w : L} (hw : w ∈ combinedStageValue A) (j : ℕ) : w ^ j ∈ combinedStageValue ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_riemann_roch_iff_valuation_le]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_combinedStageValue ih hw

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem monomial_mem_degree_stage {io : Type} {e : io → L} (he : ∀ a, e a ∈ combinedStageValue A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ combinedStageValue ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [mem_riemann_roch_iff_valuation_le]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using mul_mem_combinedStageValue (pow_mem_multiple_stage (he a) b) ih

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem homogeneous_eval_space_le_stage {io : Type} {e : io → L} (he : ∀ a, e a ∈ combinedStageValue A) (m : ℕ) :
    homogeneousEvalSpace k e m ≤ combinedStageValue ((m : ℤ) • A) := by
  rw [homogeneousEvalSpace, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ combinedStageValue _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact monomial_mem_degree_stage he d

private theorem IsSeparatingPlaneChart.exists_scaled_deriv_expansion {s : Fin 3 → L} {G : k[X][Y]}
    (h : IsSeparatingPlaneChart A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ combinedStageValue ((m : ℤ) • A)) :
    ∃ q : k[X][Y], TotalDegreeLE (m + G.natDegree) q ∧
      w * scaledPlaneDerivative s G = homogeneousEval4 (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.exists_homogeneous_derivative_repr hw
  have h0 := h.toBasePointFreeGeneratingTriple.ne_zero_of_ne_zero.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.derivative_section_eq_homogeneous, mul_left_comm, he, hq.homogeneous_eval_eq_pow_mul_aeval_aeval h0,
      hq'.homogeneous_eval_eq_pow_mul_aeval_aeval h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem exists_deriv_pow_decomposition {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : IsSeparatingPlaneChart A s G) (h' : IsSeparatingPlaneChart A s' G') (hA : A.degree = n)
    (hg : 2 * genus2 k L + 1 ≤ n)
    (hcov : ∀ P, IsRegularChartAt (chartX s) (chartY s) G P ∨ IsRegularChartAt (chartX s') (chartY s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ combinedStageValue ((m : ℤ) • A)) :
    ∃ al ∈ combinedStageValue (((m - j * n : ℕ) : ℤ) • A), ∃ hAlg2 ∈ combinedStageValue (((m - j * n : ℕ) : ℤ) • A),
      w = scaledPlaneDerivative s G ^ j * al + scaledPlaneDerivative s' G' ^ j * hAlg2 := by
  have hPowBound8 {t : Fin 3 → L} {F : k[X][Y]} (ht : IsSeparatingPlaneChart A t F) :
      F.natDegree = n ∧ scaledPlaneDerivative t F ^ j ∈ combinedStageValue (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, IsRegularChartAt (chartX t) (chartY t) F P →
          AttainsDivisorBound (((j * n : ℕ) : ℤ) • A) (scaledPlaneDerivative t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.natDegree_eq3; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := pow_mem_multiple_stage ht.derivative_section_mem_riemann_roch j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.nonvanishing_iff_good_reduction P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, hHx⟩ := hPowBound8 h
  obtain ⟨-, hHReal, hDegreeSpec⟩ := hPowBound8 h'
  have hg' : (2 * genus2 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have hIndexWeightEq : 2 * (genus2 k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, haLe4, rfl⟩, _, ⟨hAlg2, hAlBound, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((riemann_roch_eq_sup_of_no_common_zero hH hHReal (pow_ne_zero _ h.derivative_section_ne_zero)
      (pow_ne_zero _ h'.derivative_section_ne_zero) (fun P => (hcov P).imp (hHx P) (hDegreeSpec P)) hIndexWeightEq).le hw)
  rw [hD] at haLe4 hAlBound
  exact ⟨al, haLe4, hAlg2, hAlBound, rfl⟩

theorem exists_two_chart_homogeneous_decomposition {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : IsSeparatingPlaneChart A s G)
    (h' : IsSeparatingPlaneChart A s' G') (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (hcov : ∀ P, IsRegularChartAt (chartX s) (chartY s) G P ∨ IsRegularChartAt (chartX s') (chartY s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ combinedStageValue ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], TotalDegreeLE (m - n) q ∧ TotalDegreeLE (m - n) q' ∧
      w = homogeneousEval4 (m - n) q (s 0) (s 1) (s 2) * scaledPlaneDerivative s G +
        homogeneousEval4 (m - n) q' (s' 0) (s' 1) (s' 2) * scaledPlaneDerivative s' G' := by
  obtain ⟨al, haLe4, hAlg2, hAlBound, rfl⟩ := exists_deriv_pow_decomposition h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.natDegree_eq3; omega
  have hN' : G'.natDegree = n := by have := h'.natDegree_eq3; omega
  obtain ⟨q, hq, he⟩ := h.exists_scaled_deriv_expansion (by omega) haLe4
  obtain ⟨q', hq', hOneLeE4⟩ := h'.exists_scaled_deriv_expansion (by omega) hAlBound
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' hOneLeE4
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← hOneLeE4]
  ring

theorem exists_two_chart_expansion {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : IsSeparatingPlaneChart A s G)
    (h' : IsSeparatingPlaneChart A s' G') (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (hcov : ∀ P, IsRegularChartAt (chartX s) (chartY s) G P ∨ IsRegularChartAt (chartX s') (chartY s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ combinedStageValue ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], TotalDegreeLE m q ∧ TotalDegreeLE m q' ∧
      w = homogeneousEval4 m q (s 0) (s 1) (s 2) + homogeneousEval4 m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, haLe4, hAlg2, hAlBound, rfl⟩ := exists_deriv_pow_decomposition h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.natDegree_eq3; omega
  have hN' : G'.natDegree = n := by have := h'.natDegree_eq3; omega
  obtain ⟨q, hq, he⟩ := h.exists_scaled_deriv_expansion (by omega) haLe4
  obtain ⟨q', hq', hOneLeE4⟩ := h'.exists_scaled_deriv_expansion (by omega) hAlBound
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' hOneLeE4
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← hOneLeE4]
  ring

theorem homogeneous_eval_space_eq_stage {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus2 k L + 1 ≤ n) (hc : NonzeroNatCastsThrough k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = combinedStageValue A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    homogeneousEvalSpace k e m = combinedStageValue ((m : ℤ) • A) := by
  have hOneLeE4 : ∀ a, e a ∈ combinedStageValue A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (homogeneous_eval_space_le_stage hOneLeE4 m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := exists_covering_separating_charts (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := exists_two_chart_expansion h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      evalLinearTriple e la i ∈ homogeneousEvalSpace k e 1 := by
    rw [homogeneous_image_one_eq_span]
    exact evalLinearForm_mem_span e (la i)
  exact add_mem (homogenized_eval_mem_image (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (homogenized_eval_mem_image (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem exists_homogeneous_pair_decomposition {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus2 k L + 1 ≤ n) (hc : NonzeroNatCastsThrough k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = combinedStageValue A) {u v N : ℕ} {U V : L}
    (hU : U ∈ combinedStageValue ((u : ℤ) • A)) (hV : V ∈ combinedStageValue ((v : ℤ) • A)) (hU3 : U ≠ 0) (hV0 : V ≠ 0)
    (hVanish : ∀ P, AttainsDivisorBound ((u : ℤ) • A) U P ∨ AttainsDivisorBound ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ combinedStageValue ((N : ℤ) • A)) :
    ∃ b ∈ homogeneousEvalSpace k e (N - u), ∃ b' ∈ homogeneousEvalSpace k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * genus2 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have hIndexWeightEq : 2 * (genus2 k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((riemann_roch_eq_sup_of_no_common_zero hU hV hU3 hV0 hVanish hIndexWeightEq).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [homogeneous_eval_space_eq_stage hA hg hc he (by omega)]
  · rwa [homogeneous_eval_space_eq_stage hA hg hc he (by omega)]

end ArithmeticCore.FrobeniusProjectiveFiltration
