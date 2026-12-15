/- Reading edition
Identifies certificate derivatives and Jacobian determinants inside the coordinate field,
expands form values on each chart, and establishes algebraic independence of their ratios.
-/

import P.Arithmetic.C.CertificateCoordinateFieldBasis

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateHeightBoundStep

open MvPolynomial V.SchemeSetting2 Module

theorem list_map_sum_eq_fin_sum {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem range_map_prod_eq_fin_prod {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : Certificate} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (hWitness : c.IsValidCertificate N T η) (hT : ∀ i ∈ T, i < N)

include hWitness in
theorem hWeightPos : 0 < c.2.1.length := by
  by_contra h
  have h1 := hWitness.2.1
  rw [coord_eq_zero_of_ge c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (coordField c N T η) (Derivation ℚ (coordField c N T η) (coordField c N T η)))
  (hδ : ∀ l a, δ l (etaElem hWitness hT a) = if l = a then 1 else 0)

include hδ in
theorem deriv_selected_param (l : Fin T.length) (k : ℕ) : δ l (etaElemOrZero hWitness hT k) = if k = l then 1 else 0 := by
  unfold etaElemOrZero
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem embedding_deriv_field_coord (hL : SignedPolynomialCorrectness) (l : Fin T.length) (j : ℕ) :
    coordFieldSubtype c N T η (δ l (coordElem c N T η j)) = c.implicitDerivCoeff N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := hWitness.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (prepend (coordElem c N T η j) (etaElemOrZero hWitness hT)) = 0 :=
      coordFieldSubtype_injective c N T η ((embedding_val_prepend_params hWitness hT _ _).trans (hs0.trans (map_zero _).symm))
    have hNonzero : (Q.partialDerivative 0).val (prepend (coordElem c N T η j) (etaElemOrZero hWitness hT)) ≠ 0 := fun e =>
      hs1 (by rw [← embedding_field_coord, ← embedding_val_prepend_params hWitness hT, e, map_zero])
    have h := derivation_val_sum hL (δ l) (prepend (coordElem c N T η j) (etaElemOrZero hWitness hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [prepend_succ, prepend_zero, deriv_selected_param hWitness hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (coordElem c N T η j) = 0 - (Q.partialDerivative (l + 1)).val (prepend (coordElem c N T η j) (etaElemOrZero hWitness hT)) /
          (Q.partialDerivative 0).val (prepend (coordElem c N T η j) (etaElemOrZero hWitness hT)) := by
        field_simp
        linear_combination (-1 : coordField c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, embedding_val_prepend_params, embedding_val_prepend_params]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [etaElemOrZero, not_lt.2 hk]
  · rw [field_coord_eq_zero_of_ge c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← hWitness.2.2.1] at h3
    simp [Certificate.implicitDerivCoeff, List.getElem?_eq_none h3]

include hδ in
theorem columnMinor_eq_det_derivation_ratio (hL : SignedPolynomialCorrectness) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.columnMinor N T η b I = coordFieldSubtype c N T η
      (Matrix.of fun a l : Fin T.length => δ l (coordElem c N T η (I.getD a 0) / coordElem c N T η b)).det := by
  rw [RingHom.map_det]
  unfold Certificate.columnMinor
  congr 1
  ext a l
  have hNonneg6 : c.coord2 N T η b ≠ 0 := (hWitness.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, embedding_field_coord, embedding_deriv_field_coord hWitness hT δ hδ hL]
  field_simp

include hδ in
theorem field_form_chart_expansion (hL : SignedPolynomialCorrectness) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    fieldFormValue c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : coordField c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => coordElem c N T η j / coordElem c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (coordElem c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / coordElem c N T η b)).det := by
  apply coordFieldSubtype_injective c N T η
  have h7 := hWitness.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have hNonzero : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ hNonzero).2 h7
  have hDivEq2 : coordFieldSubtype c N T η ∘ (fun j => coordElem c N T η j / coordElem c N T η b) =
      fun j => c.coord2 N T η j / c.coord2 N T η b := by
    funext j
    simp [map_div₀]
  rw [embedding_field_form_value, hf, map_sum, list_map_sum_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [range_map_prod_eq_fin_prod, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, ringHom_map_val, hDivEq2]
  simp only [columnMinor_eq_det_derivation_ratio hWitness hT δ hδ hL hb, mul_assoc]

include hWitness hT in
theorem algebraic_independent_form_ratios (hL : SignedPolynomialCorrectness) (hg : SelectedAlgebraicIndependent T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => fieldFormValue c N T η (i + 1) / fieldFormValue c N T η 0 := by
  set ρ := fun i : Fin T.length => fieldFormValue c N T η (i + 1) / fieldFormValue c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := selected_params_transcendence_basis hWitness hT hL hg
  have ht : ∀ l, IsAlgebraic S (etaElem hWitness hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := hWitness.2.2.2.2.2.1 l l.2
    let y : ℕ → coordField c N T η := selectCoordinates (List.range T.length) fun i => fieldFormValue c N T η (i + 1) / fieldFormValue c N T η 0
    have hy : coordFieldSubtype c N T η ∘ y =
        selectCoordinates (List.range T.length) fun i => c.tripleForm N T η (i + 1) / c.tripleForm N T η 0 := by
      rw [comp_representative_or_zero _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, embedding_field_form_value]
    have ha : coordFieldSubtype c N T η (etaElem hWitness hT l) = selectCoordinates T η l := by
      rw [representativeOrZero_of_lt_length _ _ l.2]
      rfl
    have hVal2 : ∀ p : SearchProcedure2, coordFieldSubtype c N T η (p.val (prepend (etaElem hWitness hT l) y)) = p.val (prepend (selectCoordinates T η l)
        (selectCoordinates (List.range T.length) fun i => c.tripleForm N T η (i + 1) / c.tripleForm N T η 0)) := by
      intro p
      rw [ringHom_map_val, comp_prepend, hy, ha]
    refine is_algebraic_of_simple_relation hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, representativeOrZero_range]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact coordFieldSubtype_injective c N T η ((hVal2 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← hVal2, h, map_zero]
  have halg : Algebra.IsAlgebraic S (coordField c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end ArithmeticCore.SearchHeights2.CertificateHeightBoundStep
