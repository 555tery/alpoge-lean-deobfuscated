/- Reading edition
Expands the second Witt coordinate using the polynomial derivative and bounds monomial
substitutions to eliminate second coordinates outside the parameter set modulo relations.
-/

import P.Arithmetic.W.WittEvaluationAndDescentOperators
import P.Arithmetic.W.WittCarryAndWeightedPolynomialLifts

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_carry_eval_zero_right (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (ArithmeticCore.D.wittCarryPoly p) = 0 := by
  have h := ArithmeticCore.D.witt_add_coeff_one p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem eval_coeff_one_eq_teich_add_deriv [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have hhNonneg2 : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have hLower : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := ArithmeticCore.D.witt_add_coeff_one p e (θ - e)
    rw [add_sub_cancel, hhNonneg2, witt_carry_eval_zero_right, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have hNonneg6 : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, hhNonneg2, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [ArithmeticCore.D.witt_mul_coeff_one, hhNonneg2, hLower, hd, zero_pow hp0, zero_mul, add_zero]
  have hkReal : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, hhNonneg2, zero_mul, mul_zero]
  have hkBound5 : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [ArithmeticCore.D.witt_mul_coeff_one, pow_two, ArithmeticCore.D.witt_mul_coeff_one, WittVector.mul_coeff_zero, hhNonneg2]
    simp [hp0]
  rw [hk, ArithmeticCore.D.witt_add_coeff_one, hkBound5, hkReal, witt_carry_eval_zero_right, ArithmeticCore.D.witt_add_coeff_one, hNonneg6,
    witt_carry_eval_zero_right, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem aeval_mem_of_forall_mem {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem witt_aeval_coeff_mem_subring {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem teichmuller_coeff_mem_subring {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem aeval_coeff_zero (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section GaussianRayAgreement
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def retainedCoords (T : Finset ι) : Set (CoordIndex fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem witt_variables_coeff_of_lt_two (l : ι) (j : ℕ) (hj : j < 2) :
    (wittVariables p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [wittVariables, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem witt_variable_coeff_mem_supported {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (wittVariables p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (retainedCoords T) := by
  rw [wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem aeval_eval_nested_X_eq_eval_map {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (evalNested (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [evalNested, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem coeff_zero_pow_mem_supported (T : Finset ι) (f : MvPolynomial ι ℤ) :
    wittEvalZeroPow p K f ∈ supported K (retainedCoords T) := by
  rw [wittEvalZeroPow, wittEvalPoly, aeval_coeff_zero]
  refine Subalgebra.pow_mem _ (aeval_mem_of_forall_mem (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [witt_variables_coeff_of_lt_two p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem relation_coeff_one_sub_deriv_supported [CharP K p] (𝒟 : AlgebraicPresentation ι)
    (v : CoordIndex fun _ : ι ↦ 2) (hWitness : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (wittEvalPoly p K (𝒟.rel ⟨v.1.1, hWitness⟩)).coeff 1 - wittEvalZeroPow p K (evalNested
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, hWitness⟩))) * X v ∈
      supported K (retainedCoords 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at hWitness h1 ⊢
  subst h1
  have hrel : wittEvalPoly p K (𝒟.rel ⟨l, hWitness⟩) = ((𝒟.ν ⟨l, hWitness⟩).map
      (aeval fun i : 𝒟.T ↦ wittVariables p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (wittVariables p (fun _ : ι ↦ 2) K l) := aeval_eval_nested_X_eq_eval_map _ _ _
  rw [hrel, wittEvalZeroPow, wittEvalPoly, aeval_eval_nested_X_eq_eval_map, ← Polynomial.derivative_map,
    ← witt_variables_coeff_of_lt_two p K l 1 one_lt_two, eval_coeff_one_eq_teich_add_deriv, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((wittVariables p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (JetCoeffIndex K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then wittVariables p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ wittVariables p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 hWitness, i.2]
  have hy : ((𝒟.ν ⟨l, hWitness⟩).map (aeval fun i : 𝒟.T ↦ wittVariables p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, hWitness⟩) := by
    rw [AlgebraicPresentation.rel, aeval_eval_nested_X_eq_eval_map, hT]
    simp [y]
  rw [hy]
  refine witt_aeval_coeff_mem_subring (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine teichmuller_coeff_mem_subring _ ?_ k
    rw [witt_variables_coeff_of_lt_two p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact witt_variable_coeff_mem_supported p K hT' k
  · simp

end GaussianRayAgreement


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem specialized_eval_totalDegree_le {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (evalNested (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [evalNested, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem derivative_degree_bounds {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem witt_eval_coeff_bounds_of_total_degree_le [CharP K p] (hC : wittEvalProperties) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    wittEvalZeroPow p K f ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 c ∧
      (wittEvalPoly p K f).coeff 1 ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := pow_mem_weight_le h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem mem_weight_at_most_of_le26 {Q : JetCoeffIndex K 2 ι} {a b : ℝ} (h : Q ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 b :=
  mem_weightAtMost_iff.2 fun m hm ↦ (mem_weightAtMost_iff.1 h m hm).trans hab

private theorem monomial_mem_weight_at_most_index_weight (m : WittMultiIndex fun _ : ι ↦ 2) :
    (monomial m 1 : JetCoeffIndex K 2 ι) ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (indexWeight p 1 m) :=
  mem_weightAtMost_iff.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem prod_mem_weight_at_most10 {β : Type} (s : Finset β) (f : β → JetCoeffIndex K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [indexWeight] using monomial_mem_weight_at_most_index_weight (p := p) (K := K) (0 : WittMultiIndex fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert mul_mem_weightAtMost (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem mul_weight_at_most_mono2 (H : Submodule K (JetCoeffIndex K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * weightAtMost p (fun _ : ι ↦ 2) K 1 r ≤ H * weightAtMost p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ mem_weight_at_most_of_le26 hx h

private theorem mul_mem_mul_weight_at_most4 {H : Submodule K (JetCoeffIndex K 2 ι)} {x y : JetCoeffIndex K 2 ι} {r k : ℝ}
    (hx : x ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * weightAtMost p (fun _ : ι ↦ 2) K 1 r * weightAtMost p (fun _ : ι ↦ 2) K 1 k ≤
      H * weightAtMost p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mul_mem_weightAtMost ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def selectedDegree (D : CoordIndex (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : WittMultiIndex fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def MonomialSubstitutionBounds (H : Submodule K (JetCoeffIndex K 2 ι)) (D : CoordIndex (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : JetCoeffIndex K 2 ι) (s : CoordIndex (fun _ : ι ↦ 2) → JetCoeffIndex K 2 ι) (β : ℝ)
    (m : WittMultiIndex fun _ : ι ↦ 2) : Prop :=
  (selectedDegree D m : ℝ) ≤ indexWeight p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ selectedDegree D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      weightAtMost p (fun _ : ι ↦ 2) K 1 (indexWeight p 1 m + β * selectedDegree D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * weightAtMost p (fun _ : ι ↦ 2) K 1 (indexWeight p 1 m + β * selectedDegree D m)

variable {H : Submodule K (JetCoeffIndex K 2 ι)} {D : CoordIndex (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : JetCoeffIndex K 2 ι} {s : CoordIndex (fun _ : ι ↦ 2) → JetCoeffIndex K 2 ι} {β : ℝ}

private theorem monomial_substitution_bounds_zero : MonomialSubstitutionBounds p H D b s β 0 := by
  refine ⟨by simp [selectedDegree, indexWeight], by simp [selectedDegree], ?_, by simp⟩
  simpa [indexWeight, selectedDegree] using monomial_mem_weight_at_most_index_weight (p := p) (K := K) (0 : WittMultiIndex fun _ : ι ↦ 2)

private theorem monomial_substitution_bounds_add (hb : b ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : WittMultiIndex fun _ : ι ↦ 2} (h₁ : MonomialSubstitutionBounds p H D b s β m₁)
    (h₂ : MonomialSubstitutionBounds p H D b s β m₂) : MonomialSubstitutionBounds p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : selectedDegree D (m₁ + m₂) = selectedDegree D m₁ + selectedDegree D m₂ := map_add _ _ _
  have hg : indexWeight p 1 (m₁ + m₂) = indexWeight p 1 m₁ + indexWeight p 1 m₂ := map_add _ _ _
  have hr : indexWeight p 1 (m₁ + m₂) + β * (selectedDegree D (m₁ + m₂) : ℝ) =
      indexWeight p 1 m₁ + β * selectedDegree D m₁ + (indexWeight p 1 m₂ + β * selectedDegree D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : JetCoeffIndex K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      weightAtMost p (fun _ : ι ↦ 2) K 1 (indexWeight p 1 m₂ + β * selectedDegree D m₂) := by
    rw [e₂]
    exact mem_weight_at_most_of_le26 (mul_mem_weightAtMost (pow_mem_weight_le hb _) (monomial_mem_weight_at_most_index_weight m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact mul_mem_weightAtMost d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : JetCoeffIndex K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (mul_mem_mul_weight_at_most4 r₁ hΦ) ?_
    exact mul_weight_at_most_mono2 H (le_of_eq (by ring)) (mul_mem_mul_weight_at_most4 r₂ d₁)

private theorem monomial_substitution_bounds_single (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : CoordIndex fun _ : ι ↦ 2) : MonomialSubstitutionBounds p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : JetCoeffIndex K 2 ι) = X v := rfl
  have hdeg : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by simp [indexWeight, Finsupp.weight_single]
  have hn : selectedDegree D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [selectedDegree, Finsupp.weight_single]
  have hX' := monomial_mem_weight_at_most_index_weight (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, hdeg] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : coordWeight p v = 1 := by simp [coordWeight, hD v h, hp]
    have hr : 1 + β =
        indexWeight p 1 (Finsupp.single v 1) + β * (selectedDegree D (Finsupp.single v 1) : ℝ) := by
      simp [hdeg, hn, h, h1]
    refine ⟨by simp [hn, hdeg, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : indexWeight p 1 (Finsupp.single v 1) =
        indexWeight p 1 (Finsupp.single v 1) + β * (selectedDegree D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdeg, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold coordWeight
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, hdeg]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem monomial_substitution_bounds (hb : b ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : WittMultiIndex fun _ : ι ↦ 2) : MonomialSubstitutionBounds p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact monomial_substitution_bounds_zero
  | add m₁ m₂ h₁ h₂ => exact monomial_substitution_bounds_add hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact monomial_substitution_bounds_zero
    | succ k ih =>
      rw [Finsupp.single_add]
      exact monomial_substitution_bounds_add hb ih (monomial_substitution_bounds_single hD hs hd v)

end Substitution


section Bounds

private theorem cubic_le_add_two_pow_add_two (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem substitution_bound_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have CanMatch (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := cubic_le_add_two_pow_add_two g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := CanMatch 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem degreeOf_eq_zero_of_not_supported {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (hWitness : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact hWitness (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem weighted_second_coord_elimination : derivativeReductionStep := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : JetCoeffIndex K 2 ι := wittEvalZeroPow p K (evalNested (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : JetCoeffIndex K 2 ι := (wittEvalPoly p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : JetCoeffIndex K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have hJac : wittEvalZeroPow p K 𝒟.derivativeProduct = ∏ l, D l := by
    simp only [D, AlgebraicPresentation.derivativeProduct, wittEvalZeroPow, wittEvalPoly, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : wittEvalZeroPow p K 𝒟.derivativeProduct = D l * E l := by
    rw [hJac, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨hFirst, h2'⟩ := derivative_degree_bounds h1 fun k ↦ (h2 k).1
    exact_mod_cast (witt_eval_coeff_bounds_of_total_degree_le p K hC (specialized_eval_totalDegree_le l.1 hFirst h2')).1
  have hR (l) : R l ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (witt_eval_coeff_bounds_of_total_degree_le p K hC (specialized_eval_totalDegree_le l.1 h1 fun k ↦ (h2 k).1)).2
  have hProdBound (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine mem_weight_at_most_of_le26 (prod_mem_weight_at_most10 s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have hUpdate6 : wittEvalZeroPow p K 𝒟.derivativeProduct ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 β :=
    mem_weight_at_most_of_le26 (hJac ▸ hProdBound Finset.univ) (by linarith)
  have hX (v : CoordIndex fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 1 := by
    refine mem_weightAtMost_iff.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [indexWeight, Finsupp.weight_single, coordWeight, h, hp]
  let IsUniformizingCoord (v : CoordIndex fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : CoordIndex fun _ : ι ↦ 2) : JetCoeffIndex K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    wittEvalZeroPow p K 𝒟.derivativeProduct * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (JetCoeffIndex K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittEvalPoly p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : IsUniformizingCoord v) : s v ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (mem_weight_at_most_of_le26 (mul_mem_weightAtMost hUpdate6 (hX v h.2)) (by linarith)) ?_
    exact mem_weight_at_most_of_le26 (mul_mem_weightAtMost (hProdBound _) (hR _)) (by linarith)
  have hd (v) (h : IsUniformizingCoord v) :
      wittEvalZeroPow p K 𝒟.derivativeProduct * X v - s v ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (wittEvalPoly p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ weightAtMost p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      mem_weight_at_most_of_le26 (hProdBound _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := monomial_substitution_bounds hUpdate6 (fun v h ↦ h.2) hs' hd
  let ψ : JetCoeffIndex K 2 ι →ₐ[K] JetCoeffIndex K 2 ι := aeval (fun v ↦ if IsUniformizingCoord v then s v else X v)
  have hψ (Q : JetCoeffIndex K 2 ι) : ψ Q ∈ supported K (retainedCoords 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : IsUniformizingCoord v
      · have hWitness := relation_coeff_one_sub_deriv_supported p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (retainedCoords 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ coeff_zero_pow_mem_supported p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE hWitness)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have hVSpec3 : v.1.2 < 2 := v.2
        simp only [IsUniformizingCoord, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := substitution_bound_le_lift hL g
    rw [hβ]
    exact_mod_cast this
  have hBeta : 0 ≤ β := by rw [hβ]; positivity
  have hMon (m) (hm : m ∈ A.support) :
      indexWeight p 1 m ≤ g ∧ selectedDegree IsUniformizingCoord m ≤ g := by
    have h := mem_weightAtMost_iff.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (wittEvalZeroPow p K 𝒟.derivativeProduct ^ (g - selectedDegree IsUniformizingCoord m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, hmBound8⟩ := hMon m hm
    refine mem_weight_at_most_of_le26 (mul_mem_weightAtMost (pow_mem_weight_le hUpdate6 _) (key m).2.2.1) ?_
    rw [Nat.cast_sub hmBound8]
    nlinarith
  · refine degreeOf_eq_zero_of_not_supported (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (coeff_zero_pow_mem_supported p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * weightAtMost p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, hmBound8⟩ := hMon m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : wittEvalZeroPow p K 𝒟.derivativeProduct ^ g * monomial m (A.coeff m) -
        A.coeff m • (wittEvalZeroPow p K 𝒟.derivativeProduct ^ (g - selectedDegree IsUniformizingCoord m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if IsUniformizingCoord v then wittEvalZeroPow p K 𝒟.derivativeProduct * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * wittEvalZeroPow p K 𝒟.derivativeProduct ^ (g - selectedDegree IsUniformizingCoord m) := by
      have aut_preserves_and_inverse : (monomial m (A.coeff m) : JetCoeffIndex K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [aut_preserves_and_inverse, he, ← pow_sub_mul_pow _ hmBound8]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (mul_weight_at_most_mono2 H ?_ (mul_mem_mul_weight_at_most4 hr (pow_mem_weight_le hUpdate6 _)))
    rw [Nat.cast_sub hmBound8]
    nlinarith

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
