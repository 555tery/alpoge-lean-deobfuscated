/- Reading edition
Combines filtration estimates for Witt addition and evaluated monomials to bound the
weight interval and coefficient weights of derivatives of polynomial relations.
-/

import P.ExplicitBounds.C.CoefficientwiseWittWeightFiltrations

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem map_witt_eval {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (Construction6.wittEval p K x P) = Construction6.wittEval p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (Construction6.wittEval p K x) =
      Construction6.wittEval p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [Construction6.wittEval, WittVector.map_coeff, hφ]
    · simp [Construction6.wittEval]
  exact RingHom.congr_fun e P

private theorem witt_eval_coeff_eq_of_truncate_eq {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (Construction6.wittEval p K x P).coeff j = (Construction6.wittEval p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (Construction6.wittEval p K x) =
      (WittVector.truncate N).comp (Construction6.wittEval p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [Construction6.wittEval]) fun i => by simpa [Construction6.wittEval] using h i
  exact AdditionPullback.truncate_eq_iff_coeff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def constantWittVariables : CoordinateFamily p ι (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) :=
  CoordinateFamily.map (C : Construction6.TruncWittPoly K n ι →+* CoordPolynomial (Construction6.TruncWittPoly K n ι)
      fun _ : ι => n) (wittVariables p (fun _ : ι => n) K)

variable (p K n ι) in
private def translatedWittVariables : CoordinateFamily p ι (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) :=
  constantWittVariables p K n ι + wittVariables p (fun _ : ι => n) (Construction6.TruncWittPoly K n ι)

private theorem addition_pullback_witt_eval_coeff (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    wittAdditionPullback p (fun _ : ι => n) K ((Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) P).coeff j) =
      (Construction6.wittEval p K (translatedWittVariables p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (translatedWittVariables p K n ι) :
      Construction6.TruncWittPoly K n ι →+* CoordPolynomial (Construction6.TruncWittPoly K n ι)
          fun _ : ι => n) (Construction6.wittEval p K (wittVariables p _ K) P)).coeff j = _
  rw [map_witt_eval _ (fun a => by simp)]
  exact witt_eval_coeff_eq_of_truncate_eq (fun l => truncate_map_ev_genericWitt (translatedWittVariables p K n ι) l) P hj

private theorem eval_direction_base_eq_map (P : MvPolynomial ι (WittVector p K)) :
    Construction6.wittEval p K (constantWittVariables p K n ι) P =
      WittVector.map (C : Construction6.TruncWittPoly K n ι →+* CoordPolynomial (Construction6.TruncWittPoly K n ι)
          fun _ : ι => n)
        (Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) P) :=
  (map_witt_eval _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem lower_weight_degree_bound_zero {m : ℕ} (a : WittVector p (CoordPolynomial (Construction6.TruncWittPoly K n ι)
    fun _ : ι => n)) :
    WittAuxiliary.HasWittDegreeBound (lowerWeightFiltration p K n ι) 0 m a := fun _ _ =>
        mem_lower_weight_filtration_iff.2 fun J => mem_weight_threshold_space_of_le <| by
  simpa using indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem witt_variables_lower_weight_bound {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (lowerWeightFiltration p K n ι) 1 m (wittVariables p
        (fun _ : ι => n) (Construction6.TruncWittPoly K n ι) l) := fun j hj => by
  classical
  refine mem_lower_weight_filtration_iff.2 fun J => ?_
  rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine mem_weight_threshold_space_of_le ?_
    rw [← h, index_weight_single_one, coord_weight_eq_pow_mul_weight_scale]
    simp [AdditionPullback.mkCoord]
  · exact zero_mem _

private theorem algebra_map_mem_total_weight_zero (a : K) :
    algebraMap K (CoordPolynomial (Construction6.TruncWittPoly K n ι) fun _ : ι => n) a ∈ (totalWeightFiltration p K n ι).F 0 :=
  mem_total_weight_filtration_iff.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, index_weight_zero2, MvPolynomial.algebraMap_eq]; exact const_mem_weight_at_most a (by simp)
    · exact zero_mem _

private theorem direction_base_degree_le_one {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) 1 m (constantWittVariables p K n ι l) := fun j hj => by
  classical
  refine mem_total_weight_filtration_iff.2 fun J => ?_
  simp only [constantWittVariables, CoordinateFamily.map, WittVector.map_coeff,
    AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, index_weight_zero2, sub_zero]
    exact variable_mem_weight_at_most _ (le_of_eq (by rw [coord_weight_eq_pow_mul_weight_scale]; simp [AdditionPullback.mkCoord]))
  · exact zero_mem _

private theorem witt_variables_total_weight_bound {m : ℕ} (hm : m < n) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) 1 m (wittVariables p
        (fun _ : ι => n) (Construction6.TruncWittPoly K n ι) l) := fun j hj => by
  classical
  refine mem_total_weight_filtration_iff.2 fun J => ?_
  rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, index_weight_single_one, coord_weight_eq_pow_mul_weight_scale]
    exact one_mem_weight_at_most (by simp [AdditionPullback.mkCoord])
  · exact zero_mem _

private theorem witt_eval_degree_bound_of_total_degree_le {m : ℕ} {z : ι → WittVector p (CoordPolynomial
    (Construction6.TruncWittPoly K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) c m (Construction6.wittEval p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  rw [Construction6.wittEval, eval₂Hom_monomial]
  have h1 : WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittAuxiliary.HasWittDegreeBound.constantLift (fun w => algebra_map_mem_total_weight_zero w) (P.coeff a)
  have h2 := has_witt_degree_bound_prod_pow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono total_weight_filtration_monotone ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem witt_eval_sub_constant_degree_bound {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittAuxiliary.HasWittDegreeBound (lowerWeightFiltration p K n ι) 1 m
      (Construction6.wittEval p K (translatedWittVariables p K n ι) P - Construction6.wittEval p K (constantWittVariables p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [Construction6.wittEval, eval₂Hom_C, sub_self]; exact WittAuxiliary.HasWittDegreeBound.topPath
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : Construction6.wittEval p K (translatedWittVariables p K n ι) (P * X l) -
          Construction6.wittEval p K (constantWittVariables p K n ι) (P * X l) =
        Construction6.wittEval p K (translatedWittVariables p K n ι) P * wittVariables p
            (fun _ : ι => n) (Construction6.TruncWittPoly K n ι) l +
          (Construction6.wittEval p K (translatedWittVariables p K n ι) P - Construction6.wittEval p K (constantWittVariables p K n
              ι) P) *
            constantWittVariables p K n ι l := by
      simp only [map_mul, Construction6.wittEval, eval₂Hom_X', translatedWittVariables, Pi.add_apply]
      ring
    rw [e]
    exact (((lower_weight_degree_bound_zero _).mul (witt_variables_lower_weight_bound hm l)).of_eq2 (zero_add 1)).add
      ((hP.mul (lower_weight_degree_bound_zero _)).of_eq2 (add_zero 1))

private theorem coeff_mem_relation_interval {r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * weightScale p n) (hh : (p : ℝ) ^ j * weightScale p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ evalWeightInterval K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weightAtLeast p (fun _ : κ => n) K 1 lo ⊓ weightAtMost p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (AdditionPullback.mkCoord i j hj), Submodule.mem_inf.2
      ⟨variable_mem_weight_at_least _ (by rwa [coord_weight_eq_pow_mul_weight_scale]),
          variable_mem_weight_at_most _ (by rwa [coord_weight_eq_pow_mul_weight_scale])⟩, ev_X r _⟩
  have h := Submodule.mul_mem_mul h1
    (one_mem_weight_at_most (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem constant_coeff_mem_eval_filtration {r : CoordinateFamily p κ (Construction6.TruncWittPoly K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : CoordPolynomial (Construction6.TruncWittPoly K n ι)
        fun _ : ι => n) ∈ (evalFiltration K r c).F ((p : ℤ) ^ j) :=
  mem_eval_filtration_iff.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, index_weight_zero2, sub_zero, sub_zero]
      exact coeff_mem_relation_interval i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) weight_scale_nonneg))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem addition_pullback_witt_eval_coeff_mem (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    wittAdditionPullback p (fun _ : ι => n) K ((Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (evalFiltration K
          (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := Construction6.wittEval p K (translatedWittVariables p K n ι) (F i) - Construction6.wittEval p K (constantWittVariables p
      K n ι) (F i)
  have hT : WittAuxiliary.HasWittDegreeBound (totalWeightFiltration p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (witt_eval_degree_bound_of_total_degree_le (fun l => (direction_base_degree_le_one hm l).add
        (witt_variables_total_weight_bound hm l))
      c _ (hF i)).add (witt_eval_degree_bound_of_total_degree_le (direction_base_degree_le_one hm) c _ (hF i)).neg2
  have hG : WittAuxiliary.HasWittDegreeBound (evalFiltration K
      (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    mem_eval_filtration_of_lower_and_total (witt_eval_sub_constant_degree_bound hm (F i) j' hj') (hT j' hj')
        (by push_cast; ring) (by positivity)
  have hY : WittAuxiliary.HasWittDegreeBound (evalFiltration K
      (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (Construction6.wittEval p K (constantWittVariables p K n ι) (F i)) := fun j' hj' => by
    rw [eval_direction_base_eq_map, WittVector.map_coeff, one_mul]
    exact constant_coeff_mem_eval_filtration (Nat.cast_nonneg c) i (by omega)
  simpa [G, addition_pullback_witt_eval_coeff _ hj] using (hY.add hG) j (by omega)

private theorem addition_pullback_eval_monomial_mem (hF : ∀ i, (F i).totalDegree ≤ c) (a : WittMultiIndex fun _ : κ => n) :
    wittAdditionPullback p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (evalFiltration K (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prod_pow_mem_filtration _ a.support _ (fun v => a v) _ fun v _ =>
    addition_pullback_witt_eval_coeff_mem F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem index_weight_eq_sum_mul_scale (a : WittMultiIndex fun _ : κ => n) :
    indexWeight p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * weightScale p n := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coord_weight_eq_pow_mul_weight_scale]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem deriv_relation_monomial_mul_mem [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : WittMultiIndex fun _ : ι => n) (a : WittMultiIndex fun _ : κ => n) (hPowAux4 : t ≤ indexWeight p 1 a)
    (hak : indexWeight p 1 a ≤ k) {B : Construction6.TruncWittPoly K n ι} (hB : B ∈ weightAtMost p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      evalWeightInterval K (fun i => Construction6.wittEval p K (wittVariables p (fun _ : ι => n) K) (F i)) (t - indexWeight p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [diff_mul]
  refine sum_mem fun x hx => ?_
  have hx' : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 I := by
    rw [← index_weight_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := mem_eval_filtration_iff.1 (addition_pullback_eval_monomial_mem F c hF a) x.1
  rw [← index_weight_eq_sum_mul_scale] at h1
  have h3 := mul_mem_eval_weight_interval h1 (deriv_mem_weightedDegLe x.2 hB)
  have hx1 : 0 ≤ indexWeight p 1 x.1 := indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ indexWeight p 1 x.2 := indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) _
  have hMulWeightLe : (c : ℝ) * indexWeight p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact eval_weight_interval_mono (by linarith) hak (by linarith) h3

end expansion

theorem witt_derivative_weight_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    Construction6.WittDerivativeWeightBound p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (deriv_relation_monomial_mul_mem F c hF k t b I a
      (mem_weightedDegGeOne.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_weightAtMost_iff.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ArithBounds.WittRegularity
