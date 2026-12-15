/- Reading edition
Shows that a family of bounded integer polynomials in parameters and variables has a
bihomogenized family with bound doubled, whose evaluation at scaled inputs equals a power
of the scales times the original evaluation.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V
open ArithmeticCore.V.Vojta (Bounded2)

section ExceptionalOfGridBoundaryExceptional
variable {γ ι ω : Type}

private def coeffNorm9 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffNorm_eq_sum_of_support_subset4 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm9 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeffNorm_add_le7 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm9 (P + Q) ≤ coeffNorm9 P + coeffNorm9 Q := by
  classical
  rw [coeffNorm_eq_sum_of_support_subset4 (support_add (p := P) (q := Q)),
    coeffNorm_eq_sum_of_support_subset4 (Finset.subset_union_left (s₂ := Q.support)),
    coeffNorm_eq_sum_of_support_subset4 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeffNorm_monomial {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    coeffNorm9 (monomial m a) = a.natAbs := by
  classical
  unfold coeffNorm9
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeffNorm_sum_le3 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffNorm9 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm9 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm9]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeffNorm_add_le7 _ _).trans (Nat.add_le_add_left ih _)

private def homogenizeIndex : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def paramDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def varDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem paramDegree_add_varDegree (s : γ ⊕ ι →₀ ℕ) :
    paramDegree s + varDegree s = s.sum fun _ e => e := by
  unfold paramDegree varDegree
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def homogenizeExponent2 (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain homogenizeIndex + Finsupp.single (.inl none) (K - paramDegree s) +
    Finsupp.single (.inr (.inl none)) (K - varDegree s)

private def homogenize7 (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (homogenizeExponent2 ω K s) (P.coeff s)

private theorem evalParamsVars_monomial2 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    evaluationHom2 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [evaluationHom2, eval₂_monomial]

private theorem prod_elim_eq_pow_mul_pow {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ paramDegree s * M ^ varDegree s := by
  unfold paramDegree varDegree Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem evalParamsVars_homogenize (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evaluationHom2 c' x (homogenize7 ω K P) = (c' none * x (.inl none)) ^ K * evaluationHom2 c t P := by
  have hSubstMul : ∀ v, Sum.elim c' x (homogenizeIndex (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [homogenizeIndex, hc, hx]
  have hMonomialEval : ∀ s ∈ P.support, evaluationHom2 c' x (monomial (homogenizeExponent2 ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * evaluationHom2 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := paramDegree_add_varDegree s
    have e1 : c' none ^ paramDegree s * c' none ^ (K - paramDegree s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ varDegree s * x (.inl none) ^ (K - varDegree s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [evalParamsVars_monomial2, evalParamsVars_monomial2, homogenizeExponent2,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hSubstMul, mul_pow, Finsupp.prod_mul, prod_elim_eq_pow_mul_pow, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [homogenize7, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hMonomialEval

private theorem bounded_homogenize2 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (homogenize7 ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := paramDegree_add_varDegree s
    rw [homogenizeExponent2, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : coeffNorm9 (homogenize7 ω K P) ≤ coeffNorm9 P :=
      (coeffNorm_sum_le3 _ _).trans_eq (by simp only [coeffNorm_monomial]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end ExceptionalOfGridBoundaryExceptional

theorem exists_bounded_bihomogenization {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ) (hρ : ∀ i, Bounded2 K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, Bounded2 (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, evaluationHom2 c' x (ρ' i) = (c' none * x (.inl none)) ^ K * evaluationHom2 c t (ρ i) :=
  ⟨fun i => homogenize7 ω K (ρ i), fun i => bounded_homogenize2 K (hρ i),
    fun _ _ c' x c t hc hx i => evalParamsVars_homogenize K (ρ i) (hρ i).1 c' x c t hc hx⟩

end ArithmeticCore.FixedDegree2
