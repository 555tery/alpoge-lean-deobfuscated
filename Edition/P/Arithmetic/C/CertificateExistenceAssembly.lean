/- Reading edition
Proves list lookup lemmas for List.ofFn and combines generic transcendence data with the
tower and selection hypotheses to produce a standard coordinate certificate.
-/

import P.Arithmetic.A.AlgebraicFractionAndDerivationLemmas

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2

namespace CertificateExistenceStep

theorem ofFn_getD_of_lt {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem ofFn_getD_of_le {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem ofFn_selected_getD_eq : (fun l => (List.ofFn (selectedGenerator N η T)).getD l 0) = selectedGeneratorSequence N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [ofFn_getD_of_lt _ _ h, selected_generator_of_lt N η T h]
  · rw [ofFn_getD_of_le _ _ h, selectedGeneratorSequence, representative_or_zero_of_ge _ _ h]

theorem coe_aeval_prefix_field {σ : Type} (v : σ → prefixField N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : prefixField N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  map_aeval_int (prefixField N η).val.toRingHom v P

end CertificateExistenceStep

open CertificateExistenceStep in
theorem certificate_existence_proof : CertificateExistenceStep := by
  intro hCMul hHeightSum hMFBound N T Q η hTNeZero hT hgen hQ hGenAux2
  have hB := is_transcendence_basis_of_generic hCMul hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, hNormRoot⟩ := hHeightSum (prefixField N η) T.length (selectedGenerator N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, hSpan⟩ := hMFBound (prefixField N η) T.length N δ
    (fun i : Fin N => fieldGenerator N η i) (List.length_pos_iff.mpr hTNeZero) (adjoin_field_generators_eq_top N η) hGenAux2
  have hBAux4 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have hLengthAux3 := (hHeightSum (prefixField N η) T.length _ hBAux4).2
  obtain ⟨D, hD, hP⟩ := exists_common_denominator18 hCMul hT hQ x
  choose P hP using hP
  obtain ⟨Dc, hDAux2⟩ := exists_procedure_val_eq_aeval hCMul D
  choose unitMonomialSupport hPc using fun j => exists_procedure_val_eq_aeval hCMul (P j)
  choose hCoeffIdentity hComponent using fun j => hNormRoot (x j)
  simp only [ofFn_selected_getD_eq] at hComponent
  choose OutputIndex hWeighted2 using fun l => hLengthAux3 (selectedGenerator N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← adjoin_field_generators_eq_top N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => exists_aeval_div_of_mem_adjoin2 x (htop ▸ IntermediateField.mem_top (x := f i))
  choose BigradedExtensionSystem hCeilBound3 using fun i => exists_procedure_val_eq_aeval hCMul (rename Fin.val (A i))
  choose Reduction4 hBc using fun i => exists_procedure_val_eq_aeval hCMul (rename Fin.val (B i))
  choose e U hU using fun i b => exists_nat_mul_eq_sum_aeval_of_mem_span (fun j => x j / x b) _ (hSpan i b)
  choose Uc hUc using fun i b I => exists_procedure_val_eq_aeval hCMul (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : Certificate, c = (Dc, List.ofFn unitMonomialSupport, List.ofFn hCoeffIdentity, m, List.ofFn (fun i => (BigradedExtensionSystem i, Reduction4 i)),
      List.ofFn OutputIndex, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have hcBound3 : c.2.1 = List.ofFn unitMonomialSupport := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn hCoeffIdentity := by rw [hc]
  have hcFour : c.2.2.2.1 = m := by rw [hc]
  have hcPow : c.2.2.2.2.1 = List.ofFn (fun i => (BigradedExtensionSystem i, Reduction4 i)) := by rw [hc]
  have hSixAux : c.2.2.2.2.2.1 = List.ofFn OutputIndex := by rw [hc]
  have hSeventhBound : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have hPick : (fun k => (selectedGeneratorSequence N η T k : ℂ)) = selectCoordinates T η := funext (coe_selected_generator N η T hT)
  have hValEq4 : c.1.val (selectCoordinates T η) = (aeval (selectedGeneratorSequence N η T) D : ℂ) := by
    rw [hc1, hDAux2, coe_aeval_prefix_field, hPick]
  have hPrependInv : prepend (1 / c.1.val (selectCoordinates T η)) (selectCoordinates (List.range N) η) =
      fun k => ((prepend (aeval (selectedGeneratorSequence N η T) D)⁻¹ (fieldGenerator N η) k : prefixField N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [hValEq4]
    | succ k => exact (congrFun (coe_field_generator_eq_representative N η) k).symm
  have hCoord : ∀ j : Fin (M + 1), c.coord2 N T η j = x j := by
    intro j
    rw [Certificate.coord2, hPrependInv, hcBound3, ofFn_getD_of_lt _ _ j.2, hPc, ← coe_aeval_prefix_field, hP]
  have hPrependCast : ∀ j : Fin (M + 1),
      prepend (c.coord2 N T η j) (selectCoordinates T η) = fun k => ((prepend (x j) (selectedGeneratorSequence N η T) k : prefixField N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact hCoord j
    | succ k => exact (coe_selected_generator N η T hT k).symm
  have hFactor : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.implicitDerivCoeff N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (prepend (x j) (selectedGeneratorSequence N η T)) ((hCoeffIdentity j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (hCMul (hCoeffIdentity j) []).2.2.2.2.2.1]
      exact (hComponent j).1
    have h1 : aeval (prepend (x j) (selectedGeneratorSequence N η T)) (pderiv 0 ((hCoeffIdentity j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← derivative_val_eq_aeval_pderiv hCMul]
      exact (hComponent j).2
    have hDerivative := pderiv_relation_of_aeval_eq_zero (δ l) (selectedGeneratorSequence N η T) T.length l l.2
      (fun k hk => by rw [selectedGeneratorSequence, representative_or_zero_of_ge _ _ hk])
      (fun k hk => by rw [selected_generator_of_lt N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have hVal2 : δ l (x j) = -aeval (prepend (x j) (selectedGeneratorSequence N η T)) (pderiv ((l : ℕ) + 1) ((hCoeffIdentity j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (prepend (x j) (selectedGeneratorSequence N η T)) (pderiv 0 ((hCoeffIdentity j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination hDerivative
    rw [Certificate.implicitDerivCoeff, hc3, ofFn_getD_of_lt _ _ j.2, hPrependCast j, ← coe_val_prefix_field, ← coe_val_prefix_field, derivative_val_eq_aeval_pderiv hCMul,
      derivative_val_eq_aeval_pderiv hCMul, hVal2]
    push_cast
    ring
  have hDet3 : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.columnMinor N T η b (List.ofFn fun a => (I a : ℕ)) = ((jacobianDet8 ⇑δ fun a => x (I a) / x b : prefixField N η) : ℂ) := by
    intro b I
    rw [Certificate.columnMinor, jacobianDet8]
    refine Eq.trans ?_ (RingHom.map_det (prefixField N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [ofFn_getD_of_lt _ _ a.2, hFactor l (I a), hFactor l b, hCoord (I a), hCoord b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have hEvalEq6 : ∀ i : Fin (T.length + 1), c.tripleForm N T η i = f i := by
    intro i
    rw [Certificate.tripleForm, hcPow, ofFn_getD_of_lt _ _ i.2]
    dsimp only
    rw [hCeilBound3, hBc, aeval_rename, aeval_rename,
      show c.coord2 N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext hCoord,
      ← coe_aeval_prefix_field, ← coe_aeval_prefix_field, hAB i]
    norm_cast
  unfold Certificate.IsValidCertificate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hValEq4]
    exact_mod_cast hD
  · have := hCoord 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [hcBound3, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [hcBound3, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [hCoord ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold IsSimpleRootRelation
      rw [hc3, ofFn_getD_of_lt _ _ hj, hPrependCast ⟨j, hj⟩, ← coe_val_prefix_field, ← coe_val_prefix_field]
      exact ⟨by exact_mod_cast (hComponent _).1, by exact_mod_cast (hComponent _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← coe_field_generator_of_lt N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [hcBound3, List.length_ofFn]; exact j.2, ?_⟩
      rw [hCoord j, ← coe_field_generator_of_lt N η hi, h]
  · intro l hl
    unfold IsSimpleRootRelation
    have key : prepend (selectCoordinates T η l) (selectCoordinates (List.range T.length) fun i => c.tripleForm N T η (i + 1) / c.tripleForm N T η 0) =
        fun k => ((prepend (selectedGenerator N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          prefixField N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [prepend_zero, prepend_zero, ← selected_generator_of_lt N η T hl, coe_selected_generator N η T hT]
      | succ k =>
        rw [prepend_succ, prepend_succ]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.tripleForm N T η 0 = f 0 := hEvalEq6 0
          rw [select_coordinates_range_of_lt _ _ hk, ofFn_getD_of_lt _ _ hk, hEvalEq6 ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [representative_or_zero_of_ge _ _ (by simpa using hk), ofFn_getD_of_le _ _ (by simpa using hk)]
          rfl
    rw [hSixAux, ofFn_getD_of_lt _ _ hl, key, ← coe_val_prefix_field, ← coe_val_prefix_field]
    exact ⟨by exact_mod_cast (hWeighted2 _).1, by exact_mod_cast (hWeighted2 _).2⟩
  · intro i hi b hb
    rw [hcBound3, List.length_ofFn] at hb
    dsimp only
    rw [hSeventhBound, ofFn_getD_of_lt _ _ hi, ofFn_getD_of_lt _ _ hb]
    dsimp only
    rw [hcFour, List.map_map, Finset.sum_map_toList, hEvalEq6 ⟨i, hi⟩]
    have hU' := congrArg (fun z : prefixField N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have hDivBound : (fun j => c.coord2 N T η j / c.coord2 N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : prefixField N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [hCoord j, hCoord ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, hDivBound, ← coe_aeval_prefix_field, list_range_map_prod_eq_fin_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ofFn_getD_of_lt _ _ k.2, hDet3 ⟨b, hb⟩]

end ArithmeticCore.SearchHeights2
