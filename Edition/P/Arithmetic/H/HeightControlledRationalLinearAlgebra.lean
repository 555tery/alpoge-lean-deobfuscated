/- Reading edition
Encodes fibrewise linear relations by matrices with height-controlled entries and
constructs uniform span coefficients, kernel generators, bases, and bounded-degree
polynomial representations.
-/

module
public import P.Arithmetic.H.HeightControlledRationalFunctionRing
public import P.Arithmetic.H.HeightControlledMatrixSolutions
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
public import P.Arithmetic.B.BivariateDegreeAndHomogenization
public import P.Arithmetic.B.BivariateCurveDerivationRules
public import P.Arithmetic.B.BoundedCoordinatesInSelectedBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial FunctionFields
open scoped Polynomial.Bivariate

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
  {x y : ∀ o, K o} {G : (heightControlledRing F H)[X][Y]}

private def monicTruncation2 {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : R[X] :=
  X ^ n + ∑ j : Fin n, C (G.coeff j) * X ^ (j : ℕ)

private theorem monic_truncation_monic {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : (monicTruncation2 G n).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private theorem map_monic_truncation_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : R[X])
    (hG : (G.map f).Monic) : (monicTruncation2 G (G.map f).natDegree).map f = G.map f := by
  conv_rhs => rw [hG.as_sum]
  simp [monicTruncation2, Polynomial.map_sum, Finset.sum_range]

private theorem exists_uniform_coeff_index_bound {R : Type*} [CommRing R] {α : Type*} [Fintype α] (P : α → R[X][Y]) :
    ∃ B : ℕ, ∀ p j i, ((P p).coeff j).coeff i ≠ 0 → j < B ∧ i < B := by
  classical
  refine ⟨∑ p, ((P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1), fun p j i h => ?_⟩
  have hj : j ∈ (P p).support := mem_support_iff.2 fun h0 => h (by simp [h0])
  have h1 := le_natDegree_of_ne_zero (mem_support_iff.1 hj)
  have h2 := le_natDegree_of_ne_zero h
  have h3 := Finset.single_le_sum (f := fun j => ((P p).coeff j).natDegree) (fun _ _ => Nat.zero_le _) hj
  have h4 := Finset.single_le_sum
    (f := fun p => (P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  constructor <;> omega

private theorem aeval_aeval_eq_sum_of_total_degree {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x y : A) {D : ℕ}
    {q : R[X][Y]} (hq : TotalDegreeLE D q) :
    aevalAeval x y q = ∑ p : Fin (D + 1) × Fin (D + 1), (q.coeff p.2).coeff p.1 • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hi : ∀ j, (q.coeff j).natDegree < D + 1 := fun j => by
    by_cases h : q.coeff j = 0
    · simp [h]
    · have := hq _ j (leadingCoeff_ne_zero.2 h)
      omega
  have hj : q.natDegree < D + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · have := hq _ _ (leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 h0))
      omega
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hj]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  simp_rw [aeval_eq_sum_range' (hi _), Finset.sum_mul, smul_mul_assoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_range]

private theorem aeval_aeval_monomial {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (i j : ℕ) (a : R) : aevalAeval x y (monomial j (monomial i a)) = algebraMap R A a * x ^ i * y ^ j := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_monomial]

namespace rationalFamilyRing

variable (hG : ∀ o, IsPlaneModel (x o) (y o) (G.map (mapRingHom (heightControlledRing.value2 o))))
include hG

theorem exists_matrix_ker_eq_relations {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ rationalFamilyRing F H x y) :
    ∃ (n : ℕ) (M : Matrix (Fin n) ι (heightControlledRing F H)), ∀ o (c : ι → F o),
      ∑ i, c i • u i o = 0 ↔ (M.map (heightControlledRing.value2 o)).mulVec c = 0 := by
  classical
  obtain ⟨P, Q, hPQ⟩ := exists_common_denominator15 u hu
  let k : Ω → Fin (G.natDegree + 1) := fun o =>
    ⟨(G.map (mapRingHom (heightControlledRing.value2 o))).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
  let R : ι × Fin (G.natDegree + 1) → (heightControlledRing F H)[X][Y] := fun p => P p.1 %ₘ monicTruncation2 G p.2
  obtain ⟨B, hB⟩ := exists_uniform_coeff_index_bound R
  let ind : Fin (G.natDegree + 1) → heightControlledRing F H := fun m =>
    ⟨fun o => if k o = m then 1 else 0, heightControlledRing.mem_of_zero_or_finite_choice (fun _ : Unit => 1) fun o => by
      by_cases h : k o = m <;> simp [h]⟩
  let e := Fintype.equivFin (Fin (G.natDegree + 1) × Fin B × Fin B)
  refine ⟨_, Matrix.of fun r i => ind (e.symm r).1 * ((R (i, (e.symm r).1)).coeff (e.symm r).2.1).coeff (e.symm r).2.2,
    fun o c => ?_⟩
  set φ := mapRingHom (heightControlledRing.value2 (F := F) (H := H) o)
  have hMonic72 := (hG o).monic
  have hR : ∀ i, (R (i, k o)).map φ = (P i).map φ %ₘ G.map φ := fun i => by
    rw [← map_monic_truncation_eq φ G hMonic72]
    exact map_modByMonic φ (monic_truncation_monic G _)
  have hRealization : ∀ i, u i o * evalBivariateAt x y o Q = aevalAeval (x o) (y o) ((R (i, k o)).map φ) := fun i => by
    rw [(hPQ o).2 i, evalBivariateAt_eq, hR i]
    conv_lhs => rw [← modByMonic_add_div ((P i).map φ) (G.map φ)]
    rw [map_add, map_mul, (hG o).aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ i, c i • (R (i, k o)).map φ
  have hS : (∑ i, c i • u i o) * evalBivariateAt x y o Q = aevalAeval (x o) (y o) S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, hRealization, map_sum, map_smul]
  have hdeg : S.degree < (G.map φ).natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [hR i, ← degree_eq_natDegree hMonic72.ne_zero]
    exact degree_modByMonic_lt _ hMonic72
  have h1 : ∑ i, c i • u i o = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact (hG o).eq_zero_of_degree_lt_of_eval_zero hdeg (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ i, c i • u i o) * evalBivariateAt x y o Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right (hPQ o).1
  have hc : ∀ j a, (S.coeff j).coeff a = ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o := fun j a => by
    simp [S, finsetSum_coeff, coeff_map, φ]
  have h2 : S = 0 ↔ ∀ j a, ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o = 0 := by
    constructor
    · intro h0 j a
      rw [← hc, h0]
      simp
    · intro h0
      ext j a
      rw [hc, h0]
      simp
  rw [h1, h2, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, heightControlledRing.value_apply,
    Pi.zero_apply, Subring.coe_mul, Pi.mul_apply]
  constructor
  · intro h r
    generalize e.symm r = t
    obtain ⟨m, j, a⟩ := t
    by_cases hm : k o = m
    · subst hm
      simpa [ind, mul_comm] using h j a
    · simp [ind, hm]
  · intro h j a
    by_cases hInRange3 : j < B ∧ a < B
    · simpa [ind, mul_comm] using h (e ⟨k o, ⟨j, hInRange3.1⟩, ⟨a, hInRange3.2⟩⟩)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [show ((R (i, k o)).coeff j).coeff a = 0 from by_contra fun hNonzero => hInRange3 (hB _ _ _ hNonzero)]
      simp

theorem exists_coeffs_of_fibrewise_span {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ rationalFamilyRing F H x y)
    {w : ∀ o, K o} (hw : w ∈ rationalFamilyRing F H x y)
    (h : ∀ o, w o ∈ Submodule.span (F o) (Set.range fun i => u i o)) :
    ∃ c : ι → heightControlledRing F H, ∀ o, w o = ∑ i, (c i).1 o • u i o := by
  classical
  obtain ⟨n, M, hM⟩ := exists_matrix_ker_eq_relations hG (Option.elim' w u) fun i => by cases i <;> simp [hw, hu]
  have hrel : ∀ o (c : ι → F o), w o = ∑ i, c i • u i o ↔
      ((M.submatrix id some).map (heightControlledRing.value2 o)).mulVec c = fun r => (M r none).1 o := fun o c => by
    have := hM o (Option.elim' (-1) c)
    simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, neg_one_smul] at this
    rw [neg_add_eq_zero] at this
    rw [this, funext_iff, funext_iff]
    refine forall_congr' fun r => ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Option.elim'_none, Option.elim'_some, heightControlledRing.value_apply, Pi.zero_apply, mul_neg, mul_one]
    rw [neg_add_eq_zero, eq_comm]
  obtain ⟨c, hc⟩ := heightControlledRing.exists_mul_vec_eq_of_fibrewise_solvable (M.submatrix id some) (fun r => M r none) fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).1 (h o)
    exact ⟨c, (hrel o c).1 hc.symm⟩
  refine ⟨c, fun o => (hrel o _).2 ?_⟩
  funext r
  have := congrArg (fun v => heightControlledRing.value2 o (v r)) hc
  simpa [RingHom.map_mulVec, Function.comp_def] using this

theorem exists_common_relation_generators {ι κ : Type} [Fintype ι] [Finite κ] (u : κ → ι → ∀ o, K o)
    (hu : ∀ j i, u j i ∈ rationalFamilyRing F H x y) :
    ∃ z : ι → ι → heightControlledRing F H, ∀ o (c : ι → F o), (∀ j, ∑ i, c i • u j i o = 0) ↔
      c ∈ Submodule.span (F o) (Set.range fun a i => (z a i).1 o) := by
  obtain ⟨_⟩ := nonempty_fintype κ
  choose n M hM using fun j => exists_matrix_ker_eq_relations hG (u j) (hu j)
  obtain ⟨z, hz⟩ := heightControlledRing.exists_fibrewise_kernel_generators (Matrix.of fun (p : Σ j, Fin (n j)) i => M p.1 p.2 i)
  refine ⟨z, fun o c => ?_⟩
  rw [hz o, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [hM]
  exact ⟨fun h => funext fun p => congr_fun (h p.1) p.2, fun h j => funext fun r => congr_fun h ⟨j, r⟩⟩

omit hG in
theorem exists_fibrewise_basis_of_constant_rank {ι : Type} [Finite ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ rationalFamilyRing F H x y) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun i => u i o)) = r) :
    ∃ b : Fin r → ∀ o, K o, (∀ a, b a ∈ rationalFamilyRing F H x y) ∧ ∀ o,
      LinearIndependent (F o) (fun a => b a o) ∧
        Submodule.span (F o) (Set.range fun a => b a o) = Submodule.span (F o) (Set.range fun i => u i o) := by
  choose J hIndexJ using fun o => exists_subfamily_basis_of_finrank (k := F o) (fun i => u i o) (hr o)
  exact ⟨fun a o => u (J o a) o, fun a => finite_selection_mem u hu fun o => J o a, hIndexJ⟩

theorem exists_uniform_bivariate_rep {u v w : ∀ o, K o} (hu : u ∈ rationalFamilyRing F H x y)
    (hWitness : v ∈ rationalFamilyRing F H x y) (hw : w ∈ rationalFamilyRing F H x y) {n D : ℕ}
    (h : ∀ o, ∃ q : (F o)[X][Y], q.degree < n ∧ TotalDegreeLE D q ∧ w o = aevalAeval (u o) (v o) q) :
    ∃ q : (heightControlledRing F H)[X][Y], q.degree < n ∧ TotalDegreeLE D q ∧ ∀ o, w o = evalBivariateAt u v o q := by
  classical
  let cond : Fin (D + 1) × Fin (D + 1) → Prop := fun p => (p.1 : ℕ) + p.2 ≤ D ∧ (p.2 : ℕ) < n
  let m : Fin (D + 1) × Fin (D + 1) → ∀ o, K o := fun p o =>
    if cond p then u o ^ (p.1 : ℕ) * v o ^ (p.2 : ℕ) else 0
  have hm : ∀ p, m p ∈ rationalFamilyRing F H x y := fun p => by
    by_cases hp : cond p
    · simp only [m, hp, ite_true]
      exact mul_mem (pow_mem hu _) (pow_mem hWitness _)
    · simp only [m, hp, ite_false]
      exact zero_mem _
  obtain ⟨c, hc⟩ := exists_coeffs_of_fibrewise_span hG m hm hw fun o => by
    obtain ⟨q, hqBound, hHeightLe2_2, hq⟩ := h o
    rw [hq, aeval_aeval_eq_sum_of_total_degree _ _ hHeightLe2_2]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : cond p
    · have hmem : (fun p => m p o) p ∈ Submodule.span (F o) (Set.range fun p => m p o) :=
        Submodule.subset_span ⟨p, rfl⟩
      simp only [m, hp, ite_true] at hmem
      exact Submodule.smul_mem _ _ hmem
    · have h0 : (q.coeff p.2).coeff p.1 = 0 := by
        by_contra hNonzero
        refine hp ⟨hHeightLe2_2 _ _ hNonzero, ?_⟩
        by_contra hlt
        exact hNonzero (by rw [coeff_eq_zero_of_degree_lt (hqBound.trans_le (by exact_mod_cast not_lt.1 hlt))]; simp)
      simp [h0]
  let g : Fin (D + 1) × Fin (D + 1) → heightControlledRing F H := fun p => if cond p then c p else 0
  refine ⟨∑ p, monomial (p.2 : ℕ) (monomial (p.1 : ℕ) (g p)), ?_, ?_, fun o => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [coeff_monomial]
    split_ifs with hpj
    · have hp : ¬ cond p := fun hp => by omega
      simp [g, hp]
    · rfl
  · intro i j hNonzero
    rw [finsetSum_coeff, finsetSum_coeff] at hNonzero
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
    rw [coeff_monomial] at hp
    split_ifs at hp with h1
    · rw [coeff_monomial] at hp
      split_ifs at hp with h2
      · have hcp : cond p := by
          by_contra hcp
          exact hp (by simp [g, hcp])
        omega
      · exact absurd rfl hp
    · simp at hp
  · rw [hc o, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [evalBivariateAt_eq, Polynomial.map_monomial, coe_mapRingHom, Polynomial.map_monomial,
      aeval_aeval_monomial]
    by_cases hp : cond p <;> simp [m, g, hp, Algebra.smul_def, mul_assoc]

theorem derivation_ratio_mem (d : ∀ o, Derivation (F o) (K o) (K o)) {w : ∀ o, K o}
    (hw : w ∈ rationalFamilyRing F H x y) : (fun o => d o (w o) / d o (x o)) ∈ rationalFamilyRing F H x y := by
  classical
  have hExpMul : (fun o => d o (x o) / d o (x o)) ∈ rationalFamilyRing F H x y := by
    have h := finite_selection_mem (F := F) (H := H) (x := x) (y := y) (fun b : Bool => if b then (1 : ∀ o, K o) else 0)
      (fun b => by cases b <;> simp [one_mem, zero_mem]) (fun o => decide (d o (x o) ≠ 0))
    convert h using 1
    funext o
    by_cases h0 : d o (x o) = 0 <;> simp [h0]
  have hGEvalZero : ∀ o, evalBivariateAt x y o (derivative G) ≠ 0 := fun o h0 => by
    have hMonic72 := (hG o).monic
    rw [evalBivariateAt_eq, ← derivative_map] at h0
    have hd := (hG o).eq_zero_of_degree_lt_of_eval_zero (by
      rw [← degree_eq_natDegree hMonic72.ne_zero]
      exact degree_derivative_lt hMonic72.ne_zero) h0
    exact (hG o).nat_degree_pos.ne' (derivative_eq_zero.1 hd)
  have hY : (fun o => d o (y o) / d o (x o)) ∈ rationalFamilyRing F H x y := by
    have hm := mul_mem (neg_mem (div_mem_regularSubalgebra (eval_mem2 (x := x) (y := y) (partialX2 G))
      (eval_mem2 (x := x) (y := y) (derivative G)))) hExpMul
    convert hm using 1
    funext o
    have hc := derivation_aevalAeval (d o) (x o) (y o) (G.map (mapRingHom (heightControlledRing.value2 o)))
    rw [(hG o).aeval_eq_zero, map_zero, partialX_map, derivative_map, ← evalBivariateAt_eq,
      ← evalBivariateAt_eq] at hc
    have h2 : evalBivariateAt x y o (derivative G) * (evalBivariateAt x y o (partialX2 G) / evalBivariateAt x y o (derivative G)) =
        evalBivariateAt x y o (partialX2 G) := mul_div_cancel₀ _ (hGEvalZero o)
    have hdy : d o (y o) = -(evalBivariateAt x y o (partialX2 G) / evalBivariateAt x y o (derivative G)) * d o (x o) := by
      apply mul_left_cancel₀ (hGEvalZero o)
      linear_combination (-1 : K o) * hc + d o (x o) * h2
    simp only [Pi.mul_apply, Pi.neg_apply, hdy]
    ring
  have hAdd2 : ∀ P Q : (heightControlledRing F H)[X][Y],
      (fun o => d o (evalBivariateAt x y o P) / d o (x o)) ∈ rationalFamilyRing F H x y →
      (fun o => d o (evalBivariateAt x y o Q) / d o (x o)) ∈ rationalFamilyRing F H x y →
      (fun o => d o (evalBivariateAt x y o (P + Q)) / d o (x o)) ∈ rationalFamilyRing F H x y := fun P Q hP hQ => by
    convert add_mem hP hQ using 1
    funext o
    simp only [map_add, add_div, Pi.add_apply]
  have hmul : ∀ P Q : (heightControlledRing F H)[X][Y],
      (fun o => d o (evalBivariateAt x y o P) / d o (x o)) ∈ rationalFamilyRing F H x y →
      (fun o => d o (evalBivariateAt x y o Q) / d o (x o)) ∈ rationalFamilyRing F H x y →
      (fun o => d o (evalBivariateAt x y o (P * Q)) / d o (x o)) ∈ rationalFamilyRing F H x y := fun P Q hP hQ => by
    convert add_mem (mul_mem (eval_mem2 (x := x) (y := y) P) hQ) (mul_mem (eval_mem2 (x := x) (y := y) Q) hP) using 1
    funext o
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
    ring
  have hC : ∀ a : (heightControlledRing F H)[X],
      (fun o => d o (evalBivariateAt x y o (C a)) / d o (x o)) ∈ rationalFamilyRing F H x y := fun a => by
    induction a using Polynomial.induction_on with
    | C c =>
      convert zero_mem (rationalFamilyRing F H x y) using 1
      funext o
      simp
    | add p q hp hq => rw [C_add]; exact hAdd2 _ _ hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul _ _ h (by simpa only [evalBivariateAt_inner_X] using hExpMul)
  have key : ∀ P : (heightControlledRing F H)[X][Y],
      (fun o => d o (evalBivariateAt x y o P) / d o (x o)) ∈ rationalFamilyRing F H x y := fun P => by
    induction P using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hAdd2 _ _ hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      exact hmul _ _ h (by simpa only [evalBivariateAt_outer_X] using hY)
  obtain ⟨P, Q, h⟩ := id hw
  convert div_mem_regularSubalgebra (sub_mem (key P) (mul_mem hw (key Q))) (eval_mem2 (x := x) (y := y) Q) using 1
  funext o
  have h1 : d o (w o) * evalBivariateAt x y o Q + w o * d o (evalBivariateAt x y o Q) = d o (evalBivariateAt x y o P) := by
    rw [← (h o).2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← h1, eq_div_iff (h o).1]
  ring

end rationalFamilyRing

end ArithmeticCore.FrobeniusProjectiveFiltration
