/- Reading edition
Proves evaluation soundness for list-encoded polynomials, relates encoding sizes to degree
and coefficient L1-norm bounds, and derives strict valuation-subring inequalities and
list-section lemmas for chart certificates.
-/

module

public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.CertificateSoundness

open MvPolynomial Encodable ArithmeticCore.V.Vojta

section Values

variable {R : Type} [CommRing R]

lemma val_nil (x : ℕ → R) : SearchProcedure2.val x [] = 0 := by simp [SearchProcedure2.val]

lemma val_cons (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure2) :
    SearchProcedure2.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SearchProcedure2.val x p := by
  simp [SearchProcedure2.val]

lemma val_append (x : ℕ → R) (p q : SearchProcedure2) :
    SearchProcedure2.val x (p ++ q) = SearchProcedure2.val x p + SearchProcedure2.val x q := by
  simp [SearchProcedure2.val]

lemma map_val7 {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : SearchProcedure2) : f (SearchProcedure2.val x p) = SearchProcedure2.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [val_nil]
  | cons m p ih =>
    rw [val_cons, val_cons, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma config_val_congr {x x' : ℕ → R} {p : SearchProcedure2} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    SearchProcedure2.val x p = SearchProcedure2.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [val_cons, val_cons, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma val_eq_aeval_val_X (x : ℕ → R) (p : SearchProcedure2) :
    SearchProcedure2.val x p = aeval x (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [map_val7]
  simp

lemma additionLawsExistIff (hL : SignedPolynomialCorrectness) (p q : SearchProcedure2) :
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.sub2 q) = SearchProcedure2.val X p - SearchProcedure2.val X q ∧
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure2.val X p * SearchProcedure2.val X q ∧
    (∀ l, SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.partialDerivative l) = pderiv l (SearchProcedure2.val X p)) ∧
    (p.isZero2 = true ↔ SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma val_sub10 (hL : SignedPolynomialCorrectness) (x : ℕ → R) (p q : SearchProcedure2) :
    SearchProcedure2.val x (p.sub2 q) = SearchProcedure2.val x p - SearchProcedure2.val x q := by
  rw [val_eq_aeval_val_X, (additionLawsExistIff hL p q).1, map_sub, ← val_eq_aeval_val_X, ← val_eq_aeval_val_X]

lemma mem_and_val_mul (hL : SignedPolynomialCorrectness) (x : ℕ → R) (p q : SearchProcedure2) :
    SearchProcedure2.val x (p.mul q) = SearchProcedure2.val x p * SearchProcedure2.val x q := by
  rw [val_eq_aeval_val_X, (additionLawsExistIff hL p q).2.1, map_mul, ← val_eq_aeval_val_X, ← val_eq_aeval_val_X]

lemma val_derivative_eq_aeval_pderiv (hL : SignedPolynomialCorrectness) (x : ℕ → R) (p : SearchProcedure2) (l : ℕ) :
    SearchProcedure2.val x (p.partialDerivative l) = aeval x (pderiv l (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [val_eq_aeval_val_X, (additionLawsExistIff hL p p).2.2.1]

lemma val_eq_zero_of_is_zero (hL : SignedPolynomialCorrectness) (x : ℕ → R) {p : SearchProcedure2}
    (h : p.isZero2 = true) : SearchProcedure2.val x p = 0 := by
  rw [val_eq_aeval_val_X, (additionLawsExistIff hL p p).2.2.2.1 h, map_zero]

lemma val_ne_zero_of_is_zero_false (hL : SignedPolynomialCorrectness) {p : SearchProcedure2} (h : p.isZero2 = false) :
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (additionLawsExistIff hL p p).2.2.2] at h0
  simp [h0] at h

lemma val_dot_product (hL : SignedPolynomialCorrectness) (x : ℕ → R) : ∀ p q : List SearchProcedure2,
    SearchProcedure2.val x (SearchProcedure2.dotProduct2 p q) =
      ∑ l ∈ Finset.range p.length, SearchProcedure2.val x (p.getD l []) * SearchProcedure2.val x (q.getD l [])
  | [], q => by simp [SearchProcedure2.dotProduct2, val_nil]
  | a :: p, [] => by simp [SearchProcedure2.dotProduct2, val_nil]
  | a :: p, b :: q => by
    rw [show SearchProcedure2.dotProduct2 (a :: p) (b :: q) = a.mul b ++ SearchProcedure2.dotProduct2 p q by simp [SearchProcedure2.dotProduct2],
      val_append, mem_and_val_mul hL, val_dot_product hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma list_get_d_mem_or_eq {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma val_dot_product_eq_zero (hL : SignedPolynomialCorrectness) (x : ℕ → R) (p q : List SearchProcedure2)
    (hq : ∀ b ∈ q, SearchProcedure2.val x b = 0) : SearchProcedure2.val x (SearchProcedure2.dotProduct2 p q) = 0 := by
  rw [val_dot_product hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases list_get_d_mem_or_eq q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, val_nil, mul_zero]

lemma val_foldr_mul_eq_prod (hL : SignedPolynomialCorrectness) (x : ℕ → R) (l : List FactorCertificate) :
    SearchProcedure2.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => SearchProcedure2.val x P.1).prod := by
  induction l with
  | nil => simp [SearchProcedure2.val]
  | cons P l ih => rw [List.foldr_cons, mem_and_val_mul hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def pullbackVar {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma rename_val_pullback_var {ι : Type} (e : ι → ℕ) (p : SearchProcedure2)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (SearchProcedure2.val (pullbackVar e) p) = SearchProcedure2.val X p := by
  rw [map_val7]
  exact config_val_congr fun m hm i hi => by
    rw [pullbackVar, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma aeval_comp_val_pullback_var {ι R : Type} [CommRing R] (e : ι → ℕ) (p : SearchProcedure2)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (SearchProcedure2.val (pullbackVar e) p) = SearchProcedure2.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, rename_val_pullback_var e p hp,
    ← val_eq_aeval_val_X]

section SelectionBounds

variable {σ : Type}

def l1Norm4 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma coeff_l1_norm_eq_sum_of_subset2 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    l1Norm4 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma l1Norm_add_le4 (P Q : MvPolynomial σ ℤ) :
    l1Norm4 (P + Q) ≤ l1Norm4 P + l1Norm4 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_subset2 (s := P.support ∪ Q.support) support_add,
    coeff_l1_norm_eq_sum_of_subset2 (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_subset2 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma l1Norm_neg (P : MvPolynomial σ ℤ) : l1Norm4 (-P) = l1Norm4 P := by
  simp [l1Norm4, support_neg]

lemma l1Norm_monomial2 (d : σ →₀ ℕ) (c : ℤ) : l1Norm4 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [l1Norm4, hc]
  · simp [l1Norm4, support_monomial, hc]

lemma l1Norm_sum_le3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm4]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1Norm_add_le4 _ _).trans (by omega)

lemma l1Norm_mul_le4 (P Q : MvPolynomial σ ℤ) :
    l1Norm4 (P * Q) ≤ l1Norm4 P * l1Norm4 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (l1Norm_sum_le3 _ _).trans ?_
  calc ∑ a ∈ P.support, l1Norm4 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (l1Norm_sum_le3 _ _).trans
          (by simp [l1Norm_monomial2, Int.natAbs_mul])
    _ = l1Norm4 P * l1Norm4 Q := by rw [l1Norm4, l1Norm4, Finset.sum_mul_sum]

lemma coeff_l1_norm_one2 : l1Norm4 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', l1Norm_monomial2]
  rfl

lemma l1Norm_prod_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm4 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_one2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (l1Norm_mul_le4 _ _).trans (Nat.mul_le_mul_left _ ih)

lemma det_totalDegree_and_l1Norm_le {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, l1Norm4 (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ l1Norm4 M.det ≤ s.factorial * B ^ s := by
  have hSign : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        l1Norm4 (Equiv.Perm.sign σ' • Q) = l1Norm4 Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, l1Norm_neg]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(hSign σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (l1Norm_sum_le3 _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), l1Norm4 (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ perm7 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(hSign σ' _).2]
          refine (l1Norm_prod_le2 _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma bounded_mono40 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma pullback_var_prod_degree_and_norm (e : σ → ℕ) (L : List ℕ) :
    ((L.map (pullbackVar e)).prod).totalDegree ≤ L.length ∧
      l1Norm4 (L.map (pullbackVar e)).prod ≤ 1 := by
  induction L with
  | nil => simp [coeff_l1_norm_one2]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (pullbackVar e i).totalDegree ≤ 1 ∧ l1Norm4 (pullbackVar e i) ≤ 1 := by
      unfold pullbackVar
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, l1Norm_monomial2]; rfl⟩
      · simp [l1Norm4]
    refine ⟨(totalDegree_mul _ _).trans ?_, (l1Norm_mul_le4 _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma val_pullback_var_degree_and_norm (e : σ → ℕ) (E : ℕ) : ∀ p : SearchProcedure2, (∀ m ∈ p, m.2.length ≤ E) →
    (SearchProcedure2.val (pullbackVar e) p).totalDegree ≤ E ∧ l1Norm4 (SearchProcedure2.val (pullbackVar e) p) ≤ p.length
  | [], _ => by simp [val_nil, l1Norm4]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := pullback_var_prod_degree_and_norm e m.2
    obtain ⟨h3, h4⟩ := val_pullback_var_degree_and_norm e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (pullbackVar e)).prod).totalDegree ≤ E ∧
        l1Norm4 ((if m.1 then -1 else 1) * (m.2.map (pullbackVar e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, l1Norm_neg]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [val_cons]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (l1Norm_add_le4 _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end SelectionBounds

lemma encode_le_encode_list_of_mem {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (encode_le_encode_list_of_mem h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma encode_fst_le_encode {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma encode_snd_le_encode {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma val_pullback_var_bounds_of_encode {σ : Type} (e : σ → ℕ) {p : SearchProcedure2} {E : ℕ} (h : encode p ≤ E) :
    (SearchProcedure2.val (pullbackVar e) p).totalDegree ≤ E ∧ l1Norm4 (SearchProcedure2.val (pullbackVar e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := val_pullback_var_degree_and_norm e E p fun m hm =>
    (length_le_encode _).trans ((encode_snd_le_encode m).trans ((encode_le_encode_list_of_mem hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma bounded_val_pullback_var_of_encode {σ : Type} (e : σ → ℕ) {p : SearchProcedure2} {E : ℕ} (h : encode p ≤ E) :
    Bounded2 E (SearchProcedure2.val (pullbackVar e) p) :=
  ⟨(val_pullback_var_bounds_of_encode e h).1, (val_pullback_var_bounds_of_encode e h).2.trans Nat.lt_two_pow_self.le⟩

def squaredTowerBound (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma self_le_det_size_bound (E : ℕ) : E ≤ squaredTowerBound E := by
  unfold squaredTowerBound
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma det_degree_and_norm_le_bound {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ squaredTowerBound E ∧ s.factorial * E ^ s ≤ 2 ^ squaredTowerBound E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold squaredTowerBound; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold squaredTowerBound; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma quotOfSize_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, bounded_mono40 h hp, bounded_mono40 h hq, h1, h2⟩

lemma vars_check_eq_true_iff {a : ℕ} {L : List ℕ} {p : SearchProcedure2} :
    p.usesAllowedVariables a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [SearchProcedure2.usesAllowedVariables]

lemma var_lt_of_vars_check_nil {a : ℕ} {p : SearchProcedure2} (h : p.usesAllowedVariables a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using vars_check_eq_true_iff.1 h m hm i hi

lemma nonzero_base_check_iff {a : ℕ} {p : SearchProcedure2} :
    p.isNonzeroBelow a = true ↔ p.usesAllowedVariables a [] = true ∧ p.isZero2 = false := by
  simp [SearchProcedure2.isNonzeroBelow]

lemma val_ne_zero_of_algebraicIndependent (hL : SignedPolynomialCorrectness) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : SearchProcedure2}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.isZero2 = false) : SearchProcedure2.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : SearchProcedure2.val (pullbackVar (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    val_ne_zero_of_is_zero_false hL hz (by rw [← rename_val_pullback_var _ p hr, h, map_zero])
  rw [← aeval_comp_val_pullback_var _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (SearchProcedure2.val (pullbackVar (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma val_mem_intermediateField {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : SearchProcedure2}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : SearchProcedure2.val x p ∈ S := by
  induction p with
  | nil => rw [val_nil]; exact zero_mem S
  | cons m p ih =>
    rw [val_cons]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma valuation_list_prod_le_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma valuation_list_prod_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, hjLt⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (valuation_list_prod_le_one O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, hjLt⟩

lemma valuation_poly_val_lt_one {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : SearchProcedure2, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (SearchProcedure2.val x p) < 1
  | [], _ => by simp [val_nil]
  | m :: p, h => by
    rw [val_cons]
    refine Valuation.map_add_lt _ ?_
      (valuation_poly_val_lt_one O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact valuation_list_prod_lt_one O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma valuation_inv_lt_one_of_not_mem2 {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma exists_section_forall_of_exists {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := exists_section_forall_of_exists B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma exists_mem_zip_of_mem_right {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma get_elem_mem_zip_idx {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma coord_mul_next_eq_one_of_cert {K : Type} [Field K] (C : ChartCertificate) {x' : ℕ → K}
    (hClosed4 : ∀ q ∈ C.constraints, SearchProcedure2.val x' q = 0) {t : ℕ} (ht : t ∈ C.coneGenerators) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.constraints := by
    simp only [ChartCertificate.constraints, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := hClosed4 _ hm
  simp [SearchProcedure2.val] at h
  linear_combination h

end ArithmeticCore.V.SchemeSetting2.CertificateSoundness
