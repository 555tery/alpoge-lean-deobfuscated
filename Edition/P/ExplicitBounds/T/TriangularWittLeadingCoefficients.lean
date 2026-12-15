/- Reading edition
Shows that an upper triangular Witt substitution multiplies a coefficient of maximal
lexicographic slot degree by the corresponding product of diagonal powers.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def WeightBelow (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def HasWeightedLeadingTerm (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  WeightBelow ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma below_weight_finset_sum {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, WeightBelow ω w (f i)) : WeightBelow ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma weight_le_of_mem_monomial_support {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma eq_single_of_mem_C_mul_X_support {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma HasWeightedLeadingTerm.weight_le_of_mem_support {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : HasWeightedLeadingTerm ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact weight_le_of_mem_monomial_support ω h

private lemma mul_below_weight_of_left [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : WeightBelow ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : WeightBelow ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma mul_below_weight_of_right [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : WeightBelow ω w' Q) :
    WeightBelow ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma HasWeightedLeadingTerm.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : HasWeightedLeadingTerm ω γ e P) (hQ : HasWeightedLeadingTerm ω δ f Q) : HasWeightedLeadingTerm ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold HasWeightedLeadingTerm
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact mul_below_weight_of_left ω hP (fun _ h' => hQ.weight_le_of_mem_support ω h') d h
  · exact mul_below_weight_of_right ω (fun _ h' => weight_le_of_mem_monomial_support ω h') hQ d h

private lemma weighted_leading_term_one : HasWeightedLeadingTerm ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma weighted_leading_term_finset_prod [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, HasWeightedLeadingTerm ω (γ i) (e i) (P i)) :
    HasWeightedLeadingTerm ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_leading_term_one ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma HasWeightedLeadingTerm.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : HasWeightedLeadingTerm ω γ e P)
    (k : ℕ) : HasWeightedLeadingTerm ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using weighted_leading_term_one ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma weighted_leading_term_map_monomial [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, HasWeightedLeadingTerm ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    HasWeightedLeadingTerm ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := weighted_leading_term_finset_prod ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma HasWeightedLeadingTerm.coeff_eq_of_weight_le [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : HasWeightedLeadingTerm ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hNonzero
    exact absurd (hP e (mem_support_iff.2 hNonzero)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def lexSlotWeight (p n m : ℕ) (v : CoordIndex fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma weight_eq_toLex_slotDegree (p n m : ℕ) (I : WittMultiIndex fun _ : Fin n => m + 1) :
    Finsupp.weight (lexSlotWeight p n m) I = toLex (slotDegree p I) := by
  rw [← toLex_ofLex (Finsupp.weight (lexSlotWeight p n m) I)]
  congr 1
  funext l
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (lexSlotWeight p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, lexSlotWeight]

private lemma diagonal_prod_eq_slot_degree_prod (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : WittMultiIndex fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ slotDegree p I i := by
  classical
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem triangular_witt_coeff_of_max_degree : Basic2 := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (lexSlotWeight p n m) (Finsupp.single w 1) = lexSlotWeight p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, HasWeightedLeadingTerm (lexSlotWeight p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (ratio_scalar_descends p m a (X v)) := by
    intro v
    have hsplit : ratio_scalar_descends p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [ratio_scalar_descends, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold HasWeightedLeadingTerm
    rw [hsplit, hw]
    refine below_weight_finset_sum _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eq_single_of_mem_C_mul_X_support he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [lexSlotWeight, hi.ne', (hi.trans hgt).ne'],
        by simp [lexSlotWeight, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (lexSlotWeight p n m) d ≤ Finsupp.weight (lexSlotWeight p n m) I := by
    intro d hd
    rw [weight_eq_toLex_slotDegree, weight_eq_toLex_slotDegree]
    exact hI d hd
  have hC : ∀ b, ratio_scalar_descends p m a (C b) = C b := fun b => by simp [ratio_scalar_descends]
  have hMonomialCoeffEq : ∀ d ∈ P.support, (ratio_scalar_descends p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (weighted_leading_term_map_monomial _ (ratio_scalar_descends p m a) _ hX d).coeff_eq_of_weight_le _ (hle d hd),
          mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl hMonomialCoeffEq, Finset.sum_ite_eq', diagonal_prod_eq_slot_degree_prod]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end ArithBounds.ProjectiveEstimates.OrderedLevels
