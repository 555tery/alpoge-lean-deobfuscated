/- Reading edition
Constructs a bounded integral shear giving a nonzero constant leading coefficient and
controls the transformed polynomial's degree, coefficient sizes and evaluation.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent
open MvPolynomial

def shearMatrix {s : ℕ} (e : Fin s → ℕ) (P : IntegerPolynomialRing (s + 1)) : Polynomial (IntegerPolynomialRing s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → IntegerPolynomialRing (s + 1)) P)

def shearPolynomial2 {s : ℕ} (e : Fin s → ℕ) : IntegerPolynomialRing (s + 1) →+* Polynomial (IntegerPolynomialRing s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → IntegerPolynomialRing (s + 1))).toRingHom

theorem shear_hom_apply {s : ℕ} (e : Fin s → ℕ) (P : IntegerPolynomialRing (s + 1)) : shearPolynomial2 e P = shearMatrix e P := rfl

theorem fin_succ_equiv_int_constant {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (IntegerPolynomialRing s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* IntegerPolynomialRing s))))

theorem shear_C {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : shearMatrix e (C c) = Polynomial.C (C c) := by
  rw [shearMatrix, aeval_C, MvPolynomial.algebraMap_eq, fin_succ_equiv_int_constant]

theorem shear_X_zero {s : ℕ} (e : Fin s → ℕ) : shearMatrix e (X 0) = Polynomial.X := by
  rw [shearMatrix, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem shear_X_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    shearMatrix e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [shearMatrix, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, fin_succ_equiv_int_constant]

theorem nat_degree_shear_X_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (shearMatrix e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [shear_X_zero]
    exact Polynomial.natDegree_X_le
  · rw [shear_X_succ, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeff_one_shear_X_zero {s : ℕ} (e : Fin s → ℕ) : (shearMatrix e (X 0)).coeff 1 = 1 := by
  rw [shear_X_zero, Polynomial.coeff_X_one]

theorem coeff_one_shear_X_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (shearMatrix e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [shear_X_succ, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem shear_eq_sum_support2 {s : ℕ} (e : Fin s → ℕ) (H : IntegerPolynomialRing (s + 1)) :
    shearMatrix e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, shearMatrix e (X j) ^ a j := by
  rw [← shear_hom_apply]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, shear_hom_apply, shear_C]

theorem prod_linear_powers_degree_and_coeff {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem prod_shear_linear_coeff_pow {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (shearMatrix e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, coeff_one_shear_X_zero, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [coeff_one_shear_X_succ, map_pow]

theorem exponent_sum_eq_head_add_tail {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def dehomogenizedTopPart {s : ℕ} (H : IntegerPolynomialRing (s + 1)) : IntegerPolynomialRing s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem eval_tail_monomial {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem shear_degree_and_top_coeff {s : ℕ} (e : Fin s → ℕ) (H : IntegerPolynomialRing (s + 1)) :
    (shearMatrix e H).natDegree ≤ H.totalDegree ∧
      (shearMatrix e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (dehomogenizedTopPart H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, shearMatrix e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, shearMatrix e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := prod_linear_powers_degree_and_coeff Finset.univ (fun j => shearMatrix e (X j)) a
      (nat_degree_shear_X_le_one e)
    exact ⟨h1, h2.trans (prod_shear_linear_coeff_pow e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [shear_eq_sum_support2]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, dehomogenizedTopPart]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_tail_monomial, map_mul]
  · have hlt : (∏ j, shearMatrix e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem total_degree_top_part_le {s : ℕ} (H : IntegerPolynomialRing (s + 1)) :
    (dehomogenizedTopPart H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (total_degree_monomial_le2 _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := exponent_sum_eq_head_add_tail a
  omega

theorem top_part_ne_zero {s : ℕ} (H : IntegerPolynomialRing (s + 1)) (hH : H ≠ 0) : dehomogenizedTopPart H ≠ 0 := by
  classical
  have hNonzero : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support hNonzero fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (dehomogenizedTopPart H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [dehomogenizedTopPart, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := exponent_sum_eq_head_add_tail b
      have h2 := exponent_sum_eq_head_add_tail a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_bounded_shear_constant_lead {s : ℕ} (H : IntegerPolynomialRing (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (shearMatrix e H).leadingCoeff = C h₀ := by
  classical
  have hE := top_part_ne_zero H hH
  have hIndexWeightEq : ∀ i, (dehomogenizedTopPart H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (total_degree_top_part_le H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (dehomogenizedTopPart H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (hIndexWeightEq i)) hcon)
  obtain ⟨x, hxS, hNonzero⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at hNonzero
  refine ⟨k, eval (fun i => (k i : ℤ)) (dehomogenizedTopPart H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hNonzero, ?_⟩
  obtain ⟨h1, h2⟩ := shear_degree_and_top_coeff k H
  have hc : (shearMatrix k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact hNonzero (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (shearMatrix k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem eval_shear_sub_mul {s : ℕ} (e : Fin s → ℕ) (P : IntegerPolynomialRing (s + 1)) (t : Fin (s + 1) → ℚ) :
    (shearMatrix e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (shearPolynomial2 e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [shear_hom_apply, shear_C]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [shear_hom_apply, shear_X_zero]
      · simp [shear_hom_apply, shear_X_succ]
  exact RingHom.congr_fun h P

theorem total_degree_aeval_linear_le {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem small_fin_succ_equiv_coeff {X b s : ℕ} {f : IntegerPolynomialRing (s + 1)} (hf : Small2 X b f) (k : ℕ) :
    Small2 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold coeffNatAbsSum5
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem coeff_l1_norm_X3 {σ : Type} (i : σ) : coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, coeff_l1_norm_monomial]
  rfl

theorem total_degree_shear_subst_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : IntegerPolynomialRing (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (total_degree_monomial_le2 _ _).trans (by simp)

theorem small_shear_subst {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    Small2 X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      IntegerPolynomialRing (s + 1)) := by
  refine ⟨(total_degree_shear_subst_le_one e j).trans (by omega), ?_⟩
  have hXSucc := le_pow_of_two_le hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [coeff_l1_norm_X3]
    omega
  · simp only [Fin.cases_succ]
    refine (coeff_l1_norm_add_le _ _).trans ?_
    rw [coeff_l1_norm_X3, C_mul_X_eq_monomial, coeff_l1_norm_monomial, Int.natAbs_natCast]
    have := he i
    omega

theorem small_shear_and_degree_le (hSC : SmallPolynomialProperties) {X b s : ℕ} (e : Fin s → ℕ) (P : IntegerPolynomialRing (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : Small2 X b P) :
    SmallUnivariate X (b + b * (b + 1)) (shearMatrix e P) ∧ (shearMatrix e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (small_shear_subst e hX he)
  have hIndexWeightEq : (shearMatrix e P).natDegree ≤ b := by
    rw [shearMatrix, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((total_degree_aeval_linear_le _ (total_degree_shear_subst_le_one e) P).trans hP.1)
  exact ⟨⟨hIndexWeightEq.trans (Nat.le_add_right _ _), fun k => small_fin_succ_equiv_coeff hsub k⟩, hIndexWeightEq⟩

end ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent
