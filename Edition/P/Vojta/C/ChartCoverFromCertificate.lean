/- Reading edition
Combines local model estimates over the certificate components to produce a finite
covering family of Jacobian charts with bounded size, bounded coordinates, and bounded
inverse data, then proves the certificate bound reduction.
-/

module

public import P.Vojta.C.CertificateEvaluationAndSizeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial Encodable ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2.CertificateSoundness

private lemma exists_bounded_chart_of_certificate (hL : SignedPolynomialCorrectness) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : ChartCertificate)
    (hC : C.bounded_coordinate_chart a (a + n) = true) (hClosed4 : ∀ q ∈ C.constraints, SearchProcedure2.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : JacobianChart y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.coneGenerators, A.x i = x' t) ∧
      (∀ i, Bounded2 E (A.ρ i)) ∧ Bounded2 (squaredTowerBound E) A.inv := by
  classical
  obtain ⟨U, V, R, approxClosure, T⟩ := C
  have hShiftLift2 := hC
  simp only [ChartCertificate.bounded_coordinate_chart, ChartCertificate.coneGenerators, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at hShiftLift2
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, hKeyIneq⟩, hT⟩, hInvGen⟩, hEachNondegenerate⟩, hFormulaAux2⟩, hDegreeEstimate⟩ := hShiftLift2
  have hLengthAux2 : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (hInvGen t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (hInvGen _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (hInvGen _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have hLogEq : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with hUpper13 | hUpper13
      · exact ⟨.inr (.inl ⟨k, hUpper13⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have hRep2 : ∀ p : SearchProcedure2, p.usesAllowedVariables a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => hLogEq i (vars_check_eq_true_iff.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have hComp12 : encode V ≤ E :=
    (encode_fst_le_encode (V, R, approxClosure, T)).trans ((encode_snd_le_encode (U, V, R, approxClosure, T)).trans hE)
  have hRE : encode R ≤ E := (encode_fst_le_encode (R, approxClosure, T)).trans ((encode_snd_le_encode (V, R, approxClosure, T)).trans
    ((encode_snd_le_encode (U, V, R, approxClosure, T)).trans hE))
  have hEncodeClosure : encode approxClosure ≤ E := (encode_fst_le_encode (approxClosure, T)).trans ((encode_snd_le_encode (R, approxClosure, T)).trans
    ((encode_snd_le_encode (V, R, approxClosure, T)).trans ((encode_snd_le_encode (U, V, R, approxClosure, T)).trans hE)))
  have hMemR2 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((approxClosure.getD c []).getD l []).usesAllowedVariables a (U ++ V) = true ∧
      encode ((approxClosure.getD c []).getD l []) ≤ E := by
    intro c l
    rcases list_get_d_mem_or_eq approxClosure [] c with hc | hc
    · rcases list_get_d_mem_or_eq (approxClosure.getD c []) [] l with hl | hl
      · exact ⟨hFormulaAux2 _ hc _ hl, (encode_le_encode_list_of_mem hl).trans ((encode_le_encode_list_of_mem hc).trans hEncodeClosure)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    SearchProcedure2.val (pullbackVar e) (R.getD r [])
  let SymplecticGrowth : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => SearchProcedure2.val (pullbackVar e) ((approxClosure.getD c []).getD l [])
  have hDerivative : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : SearchProcedure2), p.usesAllowedVariables a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (SearchProcedure2.val (pullbackVar e) p)) =
        SearchProcedure2.val x' (p.partialDerivative (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      rename_val_pullback_var e p (hRep2 p hp), val_derivative_eq_aeval_pderiv hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, hLengthAux2]
  have hMAjorant : (Matrix.of fun r l : Fin V.length =>
        SearchProcedure2.val x' ((R.getD r []).partialDerivative ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => SearchProcedure2.val x' ((approxClosure.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < approxClosure.length := by have := c.isLt; omega
    have hm : (SearchProcedure2.dotProduct2 (V.map fun l => R[r].partialDerivative l) approxClosure[c]).sub2
        (if (r : ℕ) = c then [(false, [])] else []) ∈ ChartCertificate.constraints (U, V, R, approxClosure, T) := by
      simp only [ChartCertificate.constraints, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), get_elem_mem_zip_idx hr, (approxClosure[c], c), get_elem_mem_zip_idx hc, rfl⟩)
    have h := hClosed4 _ hm
    rw [val_sub10 hL, sub_eq_zero, val_dot_product hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : SearchProcedure2.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [SearchProcedure2.val]
      · have hrcCast : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, hrcCast, val_nil]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].partialDerivative l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, SymplecticGrowth.det, ?_, ?_, ?_, ?_⟩ : JacobianChart y n),
    (length_le_encode V).trans hComp12, fun i => ⟨_, hgen i, rfl⟩,
    fun r => bounded_val_pullback_var_of_encode e ((encode_le_encode_list_of_mem (hMemR2 r)).trans hRE), ?_⟩
  · intro t h0
    have := coord_mul_next_eq_one_of_cert (U, V, R, approxClosure, T) hClosed4 (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (aeval_comp_val_pullback_var e _ (hRep2 _ (hEachNondegenerate _ (hMemR2 r))) x').trans
      (hClosed4 _ (by
        simp only [ChartCertificate.constraints, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (hMemR2 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix SymplecticGrowth =
        Matrix.of fun l c : Fin V.length => SearchProcedure2.val x' ((approxClosure.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, SymplecticGrowth]
      exact aeval_comp_val_pullback_var e _ (hRep2 _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          SearchProcedure2.val x' ((R.getD r []).partialDerivative ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact hDerivative _ _ (hEachNondegenerate _ (hMemR2 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, hMAjorant, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := hDegreeEstimate _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        ChartCertificate.constraints (U, V, R, approxClosure, T) := by
      simp only [ChartCertificate.constraints, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), get_elem_mem_zip_idx ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [SearchProcedure2.val] using hClosed4 _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := hLogEq j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have hNonzero : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := coord_mul_next_eq_one_of_cert (U, V, R, approxClosure, T) hClosed4 h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff hNonzero]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := det_totalDegree_and_l1Norm_le SymplecticGrowth (D := E) (B := E)
      (fun l c => (val_pullback_var_bounds_of_encode e (hM c l).2).1)
      (fun l c => (val_pullback_var_bounds_of_encode e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := det_degree_and_norm_le_bound ((length_le_encode V).trans hComp12)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma exists_chart_cover_of_certificate (hL : SignedPolynomialCorrectness) {a n : ℕ} (P : FactorCertificate) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : SearchProcedure2.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ squaredTowerBound (encode P), ∃ A : Fin J → JacobianChart (fun i : Fin a => x i) n,
      CoversValuations A ∧ ∀ j, (A j).s ≤ squaredTowerBound (encode P) ∧
        (∀ i, QuotOfSize2 (squaredTowerBound (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, Bounded2 (squaredTowerBound (encode P)) ((A j).ρ i)) ∧
        Bounded2 (squaredTowerBound (encode P)) (A j).inv := by
  classical
  have hShiftLift2 := hP
  simp only [FactorCertificate.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hShiftLift2
  obtain ⟨⟨⟨⟨⟨⟨hWNondeg, hD⟩, hCAux4⟩, hlen⟩, hRestrict⟩, hFormulaStep⟩, hQ⟩ := hShiftLift2
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => SearchProcedure2.val x d.2 / SearchProcedure2.val x d.1).getD 0
  have hxPrimeSpec3 : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have hDNe2 : ∀ d ∈ P.2.1, SearchProcedure2.val x d.1 ≠ 0 := fun d hd =>
    val_ne_zero_of_algebraicIndependent hL hx (var_lt_of_vars_check_nil (nonzero_base_check_iff.1 (hD d hd).1).1) (nonzero_base_check_iff.1 (hD d hd).1).2
  have hEq2 : ∀ p : SearchProcedure2, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → SearchProcedure2.val x' p = SearchProcedure2.val x p :=
    fun p hp => config_val_congr fun m hm i hi => hxPrimeSpec3 i (by have := hp m hm i hi; omega)
  have hLow4 : ∀ p : SearchProcedure2, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, SearchProcedure2.val x' q = 0 := by
    intro q hq
    simp only [FactorCertificate.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [hEq2 _ (var_lt_of_vars_check_nil hWNondeg)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = SearchProcedure2.val x d.2 / SearchProcedure2.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have hWitness : SearchProcedure2.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [SearchProcedure2.val]
      rw [val_sub10 hL, mem_and_val_mul hL, hWitness, hxi, hEq2 _ (var_lt_of_vars_check_nil (hD d hdm).2),
        hEq2 _ (hLow4 _ (var_lt_of_vars_check_nil (nonzero_base_check_iff.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (hDNe2 d hdm), sub_self]
  have hClosed4 : ∀ q ∈ P.constraints, SearchProcedure2.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := exists_mem_zip_of_mem_right hFormulaStep hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := val_eq_zero_of_is_zero hL x' hz
    rw [val_sub10 hL, mem_and_val_mul hL, val_dot_product_eq_zero hL x' _ _ heq, sub_zero] at h1
    have hNonzero : SearchProcedure2.val x' r.1 ≠ 0 := by
      rw [hEq2 _ (hLow4 _ (var_lt_of_vars_check_nil (nonzero_base_check_iff.1 hs).1))]
      exact val_ne_zero_of_algebraicIndependent hL hx (var_lt_of_vars_check_nil (nonzero_base_check_iff.1 hs).1) (nonzero_base_check_iff.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left hNonzero
  have hConstraintVanish : ∀ C ∈ P.2.2.1, ∀ q ∈ C.constraints, SearchProcedure2.val x' q = 0 := fun C hC q hq =>
    hClosed4 q (by
      simp only [FactorCertificate.constraints, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have hWeightSpan : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => hxPrimeSpec3 i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have hEncodeConstraints : encode P.2.2.1 ≤ E :=
    (encode_fst_le_encode _).trans ((encode_snd_le_encode _).trans (encode_snd_le_encode P))
  have hEncodeConstraint : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (encode_le_encode_list_of_mem hC).trans hEncodeConstraints
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.coneGenerators, N < t := fun C hC t ht => by
    have h := hCAux4 C hC
    simp only [ChartCertificate.bounded_coordinate_chart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → QuotOfSize2 E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => SearchProcedure2.val x d.2 / SearchProcedure2.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have hFinrankPos : encode d ≤ E :=
        (encode_le_encode_list_of_mem hdm).trans ((encode_fst_le_encode _).trans (encode_snd_le_encode P))
      have hr : ∀ p : SearchProcedure2, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := hLow4 _ (var_lt_of_vars_check_nil (nonzero_base_check_iff.1 (hD d hdm).1).1)
      have h2 := var_lt_of_vars_check_nil (hD d hdm).2
      refine ⟨SearchProcedure2.val (pullbackVar Fin.val) d.2, SearchProcedure2.val (pullbackVar Fin.val) d.1,
        bounded_val_pullback_var_of_encode _ ((encode_snd_le_encode d).trans hFinrankPos),
        bounded_val_pullback_var_of_encode _ ((encode_fst_le_encode d).trans hFinrankPos), ?_, ?_⟩
      · rw [aeval_comp_val_pullback_var _ _ (hr _ h1) x]
        exact hDNe2 d hdm
      · rw [aeval_comp_val_pullback_var _ _ (hr _ h1) x, aeval_comp_val_pullback_var _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (hDNe2 d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : JacobianChart (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).coneGenerators, A.x i = x' t) ∧ (∀ i, Bounded2 E (A.ρ i)) ∧
      Bounded2 (squaredTowerBound E) A.inv := fun j =>
    exists_bounded_chart_of_certificate hL x' _ (fun i => hxPrimeSpec3 i (by have := i.isLt; omega)) _
      (hCAux4 _ (List.getElem_mem _)) (hConstraintVanish _ (List.getElem_mem _)) hWeightSpan
      (hEncodeConstraint _ (List.getElem_mem _))
  choose A hAs hAx hARhoLeSq hInv13 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (hEncodeConstraints.trans (self_le_det_size_bound E)), A, ?_,
    fun j => ⟨(hAs j).trans (self_le_det_size_bound E), fun i => ?_,
      fun i => bounded_mono40 (self_le_det_size_bound E) (hARhoLeSq j i), hInv13 j⟩⟩
  · intro O hO
    by_contra hno
    have hExclusion2 : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have hBadCard : ∀ l ∈ P.2.2.1.map (fun C => C.coneGenerators.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := hExclusion2 ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        coord_mul_next_eq_one_of_cert _ (hConstraintVanish _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, hReduction3⟩ := exists_section_forall_of_exists _ _ hBadCard
    obtain ⟨intCast_mulVec_eq, hcSpec⟩ := exists_mem_zip_of_mem_right hlen hch
    obtain ⟨⟨hFourK, hus⟩, hMon⟩ := hRestrict _ hcSpec
    have hZipLeftMem : intCast_mulVec_eq ∈ P.2.2.2.1 := (List.of_mem_zip hcSpec).1
    have hVal2 : SearchProcedure2.val x' intCast_mulVec_eq.1 = SearchProcedure2.val x' intCast_mulVec_eq.2 := by
      rw [← sub_eq_zero, ← val_sub10 hL]
      exact hClosed4 _ (by
        simp only [FactorCertificate.constraints, List.mem_append, List.mem_map]
        exact Or.inr ⟨intCast_mulVec_eq, hZipLeftMem, rfl⟩)
    have hUpper : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [hxPrimeSpec3 i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.2) < 1 := by
      refine valuation_poly_val_lt_one O x' intCast_mulVec_eq.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases vars_check_eq_true_iff.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (hUpper i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := hReduction3 i h
          exact (valuation_inv_lt_one_of_not_mem2 O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := hMon m hm
        refine ⟨i, hi, ?_⟩
        rcases vars_check_eq_true_iff.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := hReduction3 i h
          exact valuation_inv_lt_one_of_not_mem2 O hu1 hu2
    have hSupportSubset : ∀ m ∈ intCast_mulVec_eq.1, ∀ i ∈ m.2, i < a := var_lt_of_vars_check_nil (nonzero_base_check_iff.1 hFourK).1
    have hS : SearchProcedure2.val x' intCast_mulVec_eq.1 ∈ gen (fun i : Fin a => x i) := val_mem_intermediateField _ fun m hm i hi => by
      rw [hxPrimeSpec3 i (by have := hSupportSubset m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, hSupportSubset m hm i hi⟩, rfl⟩
    have hNonzero : SearchProcedure2.val x' intCast_mulVec_eq.1 ≠ 0 := by
      have hN' : ∀ m ∈ intCast_mulVec_eq.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := hSupportSubset m hm i hi; omega
      rw [hEq2 _ (hLow4 _ hN')]
      exact val_ne_zero_of_algebraicIndependent hL hx hN' (nonzero_base_check_iff.1 hFourK).2
    have hinv : O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.1 * (SearchProcedure2.val x' intCast_mulVec_eq.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.1) * O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.1)⁻¹
          ≤ O.valuation (SearchProcedure2.val x' intCast_mulVec_eq.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, hVal2]; exact hlt
    rw [mul_inv_cancel₀ hNonzero, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact quotOfSize_mono2 (self_le_det_size_bound E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem certificate_bound_reduction : CertificateBoundReduction := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [checkFactorization, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hProdBound, imported_bound_spec⟩ := hc
  have h0 := val_eq_zero_of_is_zero hL x hProdBound
  rw [val_sub10 hL, hw, zero_sub, neg_eq_zero, val_foldr_mul_eq_prod hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, hIndexJ, A, hA, hAct3⟩ := exists_chart_cover_of_certificate hL P (imported_bound_spec P hPc) x hx hP0 htop
  have hg : squaredTowerBound (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, hPowLe⟩, hlift⟩ := hG
    have hGrowthLe3 : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (hPowLe b))
    have CanMatch : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (hGrowthLe3 _)
    have hP : encode P ≤ encode c := encode_le_encode_list_of_mem hPc
    refine le_trans ?_ ((CanMatch 97).trans (hlift _))
    change squaredTowerBound (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc squaredTowerBound (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (hPowLe _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := hPowLe _
  intro g
  exact ⟨J, hIndexJ.trans hg, A, hA, fun j => ⟨(hAct3 j).1.trans hg, fun i => quotOfSize_mono2 hg ((hAct3 j).2.1 i),
    fun i => bounded_mono40 hg ((hAct3 j).2.2.1 i), bounded_mono40 hg (hAct3 j).2.2.2⟩⟩

end ArithmeticCore.V.SchemeSetting2
