/- Reading edition
Develops homogeneous polynomial maps, derives dimension and elimination results for
ternary forms, and proves pullback finiteness, injectivity, and Jacobian formulas for
compositions and iterates.
-/

import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev ArithmeticCompatibleForms (k : Type) [CommSemiring k] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) k

def CoordDual {k σ : Type} [CommSemiring k] (A : MvPolynomial σ k) : Prop := A ≠ 0 ∧ A.IsHomogeneous A.totalDegree

structure HomogeneousSelfMap (k : Type) [Field k] (N : ℕ) where
  F : Fin (N + 1) → ArithmeticCompatibleForms k N
  d : ℕ
  d_pos : 0 < d
  hom : ∀ i, (F i).IsHomogeneous d
  hSolutions : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section MvPolyField
variable {k σ : Type} [Field k] {A B : MvPolynomial σ k}
theorem aeval_smul_of_homogeneous2 {L : Type} [CommRing L] [Algebra k L] {m : ℕ} (h : A.IsHomogeneous m) (c : L) (y : σ → L) :
    aeval (c • y) A = c ^ m * aeval y A := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  simp [mul_pow]

def homogeneousComponentSeries : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
  aeval ((Polynomial.X : Polynomial (MvPolynomial σ k)) • fun s => Polynomial.C (X s))

theorem component_series_of_homogeneous {m : ℕ} (h : A.IsHomogeneous m) : homogeneousComponentSeries A = Polynomial.C A * Polynomial.X ^ m := by
  rw [homogeneousComponentSeries, aeval_smul_of_homogeneous2 h, mul_comm]
  congr 1
  clear h
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_component_series (A : MvPolynomial σ k) (n : ℕ) : (homogeneousComponentSeries A).coeff n = homogeneousComponent n A := by
  conv_lhs => rw [← sum_homogeneousComponent A, map_sum]
  simp only [component_series_of_homogeneous (homogeneousComponent_isHomogeneous _ _), Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (homogeneousComponent_eq_zero _ _ (by omega)).symm

theorem CoordDual.of_homogeneous_ne_zero {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : CoordDual A ∧ A.totalDegree = m := ⟨⟨h0, by rwa [h.totalDegree h0]⟩, h.totalDegree h0⟩

theorem CoordDual.mul (hA : CoordDual A) (hB : CoordDual B) : CoordDual (A * B) := (CoordDual.of_homogeneous_ne_zero (hA.2.mul hB.2) (mul_ne_zero hA.1 hB.1)).1

theorem CoordDual.of_dvd3 (hB : CoordDual B) (h : A ∣ B) : CoordDual A := by
  obtain ⟨D, rfl⟩ := h
  have h1 := component_series_of_homogeneous hB.2
  rw [map_mul, Polynomial.C_mul_X_pow_eq_monomial] at h1
  have h2 : homogeneousComponentSeries A * homogeneousComponentSeries D ≠ 0 := by rw [h1]; simpa using hB.1
  have h3 := Polynomial.natDegree_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
  have h4 := Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)
  rw [h1, Polynomial.natDegree_monomial_eq _ hB.1] at h3
  rw [h1, Polynomial.natTrailingDegree_monomial hB.1] at h4
  have h5 := Polynomial.natTrailingDegree_le_natDegree (homogeneousComponentSeries A)
  have hBLe14 := Polynomial.natTrailingDegree_le_natDegree (homogeneousComponentSeries D)
  have h7 : (∑ i ∈ Finset.range (A.totalDegree + 1), homogeneousComponent i A).IsHomogeneous
      (homogeneousComponentSeries A).natDegree := IsHomogeneous.sum _ _ _ fun i _ => by
    rcases lt_trichotomy i (homogeneousComponentSeries A).natDegree with hi | rfl | hi
    · rw [← coeff_component_series, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)]
      exact isHomogeneous_zero _ _ _
    · exact homogeneousComponent_isHomogeneous _ _
    · rw [← coeff_component_series, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      exact isHomogeneous_zero _ _ _
  rw [sum_homogeneousComponent] at h7
  exact (CoordDual.of_homogeneous_ne_zero h7 (left_ne_zero_of_mul hB.1)).1

theorem CoordDual.dvd_homogeneous_component (hA : CoordDual A) (h : A ∣ B) (n : ℕ) : A ∣ homogeneousComponent n B := by
  obtain ⟨D, rfl⟩ := h
  rw [← coeff_component_series, map_mul, component_series_of_homogeneous hA.2, mul_assoc, Polynomial.coeff_C_mul]
  exact dvd_mul_right _ _

theorem aeval_smul_of_is_homogeneous {L : Type} [CommRing L] [Algebra k L] {m : ℕ} (h : A.IsHomogeneous m) (c : L) (y : σ → L) :
    aeval (c • y) A = c ^ m * aeval y A := aeval_smul_of_homogeneous2 h c y

theorem exists_squarefree_divisor_dvd_pow [Finite σ] (h : A ≠ 0) : ∃ ρ, Squarefree ρ ∧ ρ ∣ A ∧ ∃ n, A ∣ ρ ^ n := by
  obtain ⟨ρ, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero h
  exact ⟨ρ, h1, h2, n, h3⟩

theorem prime_sq_dvd_of_dvd_pderivs_aux [CharZero k] {Q : MvPolynomial σ k} (hQ : Prime Q) (h : Q ∣ A)
    (h' : ∀ c, Q ∣ pderiv c A) : Q ^ 2 ∣ A := by
  classical
  obtain ⟨D, rfl⟩ := h
  rw [pow_two]
  refine mul_dvd_mul_left _ (by_contra fun hD => ?_)
  have h1 : ∀ c, pderiv c Q = 0 := fun c => by_contra fun h0 => by
    have h2 := h' c
    rw [pderiv_mul, dvd_add_left (dvd_mul_right _ _)] at h2
    have h3 := totalDegree_le_of_dvd_of_isDomain ((hQ.dvd_or_dvd h2).resolve_right hD) h0
    obtain ⟨m, hm, h4⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0)
      fun s : σ →₀ ℕ => s.sum fun _ e => e
    have hFour2 : (pderiv c Q).totalDegree = m.sum fun _ e => e := h4
    have h5 := mem_support_iff.1 hm
    rw [coeff_pderiv] at h5
    have hBLe14 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul h5))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hBLe14
    omega
  have h2 : Q = C (Q.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hm
      have h3 := coeff_pderiv (i := c) Q (m - Finsupp.single c 1)
      rw [h1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Ne.symm hc)))] at h3
      exact (mul_eq_zero.1 (h3.symm.trans (by simp))).resolve_right (Nat.cast_add_one_ne_zero _)
  refine hQ.not_unit ?_
  rw [h2]
  exact (Ne.isUnit fun h0 => hQ.ne_zero (by rw [h2, h0, C_0])).map C

theorem exists_pderiv_not_dvd_of_squarefree [CharZero k] [Finite σ] {Q ρ : MvPolynomial σ k} (hQ : Prime Q) (hρ : Squarefree ρ) (h : Q ∣ ρ) :
    ∃ c, ¬ Q ∣ pderiv c ρ := by
  by_contra hc
  exact hQ.not_unit (hρ Q (pow_two Q ▸ prime_sq_dvd_of_dvd_pderivs_aux hQ h fun c => by_contra fun h1 => hc ⟨c, h1⟩))

theorem prime_sq_dvd_of_dvd_pderivs [CharZero k] {Q : MvPolynomial σ k} (hQ : Prime Q) (h : Q ∣ A)
    (h' : ∀ c, Q ∣ pderiv c A) : Q ^ 2 ∣ A := prime_sq_dvd_of_dvd_pderivs_aux hQ h h'


theorem twice_finrank_ternary_forms (m : ℕ) :
    2 * Module.finrank k (homogeneousSubmodule (Fin 3) k m) = (m + 1) * (m + 2) := by
  have h : homogeneousSubmodule (Fin 3) k m = restrictSupport k
      ((Finset.univ.finsuppAntidiag m : Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
    congr 1
    ext d
    simp [Finsupp.degree_eq_sum]
  have h2 : 2 * (m + 2).choose m = (m + 1) * (m + 2) := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih =>
      have h3 : (m + 2).choose (m + 1) = m + 2 := Nat.choose_succ_self_right (m + 1)
      rw [show m + 1 + 2 = m + 2 + 1 from rfl, Nat.choose_succ_succ', mul_add, ih, h3]; ring
  rw [h, Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, ← h2]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + m - 1 = m + 2 by omega]

def formQuotientMap (Γ : ArithmeticCompatibleForms k 2) (m : ℕ) : homogeneousSubmodule (Fin 3) k m →ₗ[k] ArithmeticCompatibleForms k 2 ⧸ Ideal.span {Γ} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {Γ})).toLinearMap ∘ₗ (homogeneousSubmodule (Fin 3) k m).subtype

theorem form_quotient_eq_zero_iff_dvd {Γ : ArithmeticCompatibleForms k 2} {m : ℕ} (x : homogeneousSubmodule (Fin 3) k m) :
    formQuotientMap Γ m x = 0 ↔ Γ ∣ x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem finite_ternary_forms (m : ℕ) : Module.Finite k (homogeneousSubmodule (Fin 3) k m) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ m)

theorem twice_finrank_form_quotient_range {Γ : ArithmeticCompatibleForms k 2} (hΓ : CoordDual Γ) (n : ℕ) :
    2 * Module.finrank k (LinearMap.range (formQuotientMap Γ (n + Γ.totalDegree))) + (n + 1) * (n + 2)
      = (n + Γ.totalDegree + 1) * (n + Γ.totalDegree + 2) := by
  have := finite_ternary_forms (k := k) (n + Γ.totalDegree)
  let μ : homogeneousSubmodule (Fin 3) k n →ₗ[k] homogeneousSubmodule (Fin 3) k (n + Γ.totalDegree) :=
    (LinearMap.mulRight k Γ).restrict fun x hx => IsHomogeneous.mul hx hΓ.2
  have h1 : Function.Injective μ := fun x y h =>
    Subtype.ext (mul_right_cancel₀ hΓ.1 (congrArg Subtype.val h))
  have h2 : LinearMap.ker (formQuotientMap Γ (n + Γ.totalDegree)) = LinearMap.range μ := by
    ext x
    rw [LinearMap.mem_ker, form_quotient_eq_zero_iff_dvd]
    refine ⟨fun ⟨D, hD⟩ => ⟨⟨homogeneousComponent n D, homogeneousComponent_isHomogeneous _ _⟩,
      Subtype.ext ?_⟩, by rintro ⟨y, rfl⟩; exact dvd_mul_left _ _⟩
    have h3 := coeff_component_series (x : ArithmeticCompatibleForms k 2) (n + Γ.totalDegree)
    rw [homogeneousComponent_of_mem x.2, if_pos rfl] at h3
    rw [← h3, hD, map_mul, component_series_of_homogeneous hΓ.2, mul_right_comm, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_C_mul, coeff_component_series]
    exact mul_comm _ _
  rw [← twice_finrank_ternary_forms (k := k), ← twice_finrank_ternary_forms (k := k), ← LinearMap.finrank_range_add_finrank_ker
    (formQuotientMap Γ (n + Γ.totalDegree)), h2, LinearMap.finrank_range_of_inj h1, mul_add]

theorem exists_dependence_mod_form_aux {Γ : ArithmeticCompatibleForms k 2} (hΓ : CoordDual Γ) {ι : Type} [Fintype ι] (m : ℕ) (A : ι → ArithmeticCompatibleForms k 2)
    (hA : ∀ i, (A i).IsHomogeneous m) (h : Γ.totalDegree * (m + 2) < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ Γ ∣ ∑ i, c i • A i := by
  have := finite_ternary_forms (k := k) m
  have h1 : Module.finrank k (LinearMap.range (formQuotientMap Γ m)) ≤ Γ.totalDegree * (m + 2) := by
    rcases le_or_gt Γ.totalDegree m with hm | hm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h2 := twice_finrank_form_quotient_range hΓ n
      nlinarith [Nat.zero_le (Γ.totalDegree * Γ.totalDegree)]
    · have h2 := LinearMap.finrank_range_le (formQuotientMap Γ m)
      have h3 := twice_finrank_ternary_forms (k := k) m
      have h4 : (m + 1) * (m + 2) ≤ Γ.totalDegree * (m + 2) := Nat.mul_le_mul_right _ hm
      omega
  have h2 : ¬ LinearIndependent k fun i => (formQuotientMap Γ m).rangeRestrict ⟨A i, hA i⟩ := fun h3 => by
    have := h3.fintype_card_le_finrank
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h2
  refine ⟨c, fun h0 => hi (congrFun h0 i), ?_⟩
  simp only [← map_smul, ← map_sum] at hc
  simpa using (form_quotient_eq_zero_iff_dvd _).1 (congrArg Subtype.val hc)

theorem exists_independent_forms_mod_aux {β : ArithmeticCompatibleForms k 2} (hβ : CoordDual β) (n : ℕ) : ∃ A : Fin (β.totalDegree * n) → ArithmeticCompatibleForms k 2,
    (∀ i, (A i).IsHomogeneous (n + β.totalDegree)) ∧
      ∀ c : Fin (β.totalDegree * n) → k, β ∣ ∑ i, c i • A i → c = 0 := by
  obtain ⟨v, hWitness⟩ := exists_linearIndependent_of_le_finrank (R := k) (n := β.totalDegree * n)
    (M := LinearMap.range (formQuotientMap β (n + β.totalDegree))) (by
      have h2 := twice_finrank_form_quotient_range hβ n
      nlinarith [Nat.zero_le (β.totalDegree * β.totalDegree)])
  choose x hx using fun i => LinearMap.mem_range.1 (v i).2
  refine ⟨fun i => x i, fun i => (x i).2, fun c hc =>
    funext (Fintype.linearIndependent_iff.1 hWitness c (Subtype.ext ?_))⟩
  have h := (form_quotient_eq_zero_iff_dvd (Γ := β) (∑ i, c i • x i)).2 (by simpa using hc)
  simp only [map_sum, map_smul, hx] at h
  rw [Submodule.coe_sum]
  exact h

theorem elim {A B : ArithmeticCompatibleForms k 2} (hA : CoordDual A) (hB : CoordDual B) (h : IsRelPrime A B) (i j : Fin 3) (hij : i ≠ j) :
    ∃ (ρ : Polynomial k) (U V : ArithmeticCompatibleForms k 2), ρ ≠ 0 ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : Fin 3 → L), y i = 1 →
      Polynomial.aeval (y j) ρ = aeval y U * aeval y A + aeval y V * aeval y B := by
  obtain ⟨n, hn⟩ : ∃ n, n = A.totalDegree * (B.totalDegree + A.totalDegree + 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = B.totalDegree + (n + A.totalDegree) := ⟨_, rfl⟩
  obtain ⟨M, hM, hM'⟩ := exists_independent_forms_mod_aux hA n
  obtain ⟨c, hc, U, hU⟩ := exists_dependence_mod_form_aux hA m
    (Sum.elim (fun r => B * M r) fun t : Fin (m + 1) => X i ^ (m - t) * X j ^ (t : ℕ))
    (by
      rintro (r | t)
      · exact hm ▸ hB.2.mul (hM r)
      · have := (isHomogeneous_X_pow (R := k) i (m - t)).mul (isHomogeneous_X_pow j t)
        rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 t.2)] at this)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hm]; nlinarith)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_smul_comm _ B,
    ← Finset.mul_sum] at hU
  refine ⟨∑ t : Fin (m + 1), Polynomial.monomial t (c (Sum.inr t)), U, -∑ r, c (Sum.inl r) • M r,
    fun h0 => hc ?_, fun L _ _ y hy => ?_⟩
  · have h1 : ∀ t, c (Sum.inr t) = 0 := fun t => by
      simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · t) h0
    simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at hU
    have h2 := hM' _ (h.dvd_of_dvd_mul_left ⟨U, hU⟩)
    funext x
    rcases x with r | t
    · exact congrFun h2 r
    · exact h1 t
  · generalize ∑ r, c (Sum.inl r) • M r = V at hU
    have h1 := congrArg (aeval y) hU
    simp only [map_add, map_mul, map_sum, map_smul, map_pow, aeval_X, hy, one_pow, one_mul] at h1
    simp only [map_sum, Polynomial.aeval_monomial, ← Algebra.smul_def, map_neg]
    linear_combination h1


theorem exists_dependence_mod_form {Γ : ArithmeticCompatibleForms k 2} (hΓ : CoordDual Γ) {ι : Type} [Fintype ι] (m : ℕ) (A : ι → ArithmeticCompatibleForms k 2)
    (hA : ∀ i, (A i).IsHomogeneous m) (h : Γ.totalDegree * (m + 2) < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ Γ ∣ ∑ i, c i • A i := exists_dependence_mod_form_aux hΓ m A hA h


theorem exists_independent_forms_mod {β : ArithmeticCompatibleForms k 2} (hβ : CoordDual β) (n : ℕ) : ∃ A : Fin (β.totalDegree * n) → ArithmeticCompatibleForms k 2,
    (∀ i, (A i).IsHomogeneous (n + β.totalDegree)) ∧ ∀ c : Fin (β.totalDegree * n) → k, β ∣ ∑ i, c i • A i → c = 0 := exists_independent_forms_mod_aux hβ n


theorem exists_homogeneous_power_identity [IsAlgClosed k] [Finite σ] {ι : Type} [Fintype ι] (G : ι → MvPolynomial σ k) (e : ℕ)
    (hG : ∀ i, (G i).IsHomogeneous e) (h : ∀ y : σ → k, (∀ i, eval y (G i) = 0) → y = 0) :
    ∃ (M : ℕ) (q : σ → ι → MvPolynomial σ k), (∀ s i, (q s i).IsHomogeneous M) ∧
      ∀ s, ∑ i, q s i * G i = X s ^ (M + e) := by
  have := Fintype.ofFinite σ
  have h1 : ∀ s, ∃ n, X s ^ n ∈ Ideal.span (Set.range G) := fun s => by
    have h2 : X s ∈ (Ideal.span (Set.range G)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro y hy
      rw [aeval_X, h y fun i => by simpa using hy _ (Ideal.subset_span ⟨i, rfl⟩)]
      rfl
    exact h2
  choose n hn using h1
  choose p hp using fun s => Ideal.mem_span_range_iff_exists_fun.1
    (Ideal.pow_mem_of_pow_mem _ (hn s) (show n s ≤ Finset.univ.sup n + e from
      (Finset.le_sup (Finset.mem_univ s)).trans (Nat.le_add_right _ _)))
  refine ⟨Finset.univ.sup n, fun s i => homogeneousComponent _ (p s i),
    fun s i => homogeneousComponent_isHomogeneous _ _, fun s => ?_⟩
  have h2 := congrArg (fun A => (homogeneousComponentSeries A).coeff (Finset.univ.sup n + e)) (hp s)
  simp only [component_series_of_homogeneous (isHomogeneous_X_pow s _), Polynomial.coeff_C_mul_X_pow, if_true] at h2
  rw [← h2, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, component_series_of_homogeneous (hG i), ← mul_assoc, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C,
    coeff_component_series]

end MvPolyField

namespace HomogeneousSelfMap
variable {k : Type} [Field k] {N : ℕ} (f g : HomogeneousSelfMap k N)

def pull : ArithmeticCompatibleForms k N →ₐ[k] ArithmeticCompatibleForms k N := bind₁ f.F
def map_mem2 {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) : Fin (N + 1) → L := fun i => aeval y (f.F i)
def base_scale_input : ArithmeticCompatibleForms k N := (Matrix.of fun i j => pderiv j (f.F i)).det

theorem aeval_pull {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) (A : ArithmeticCompatibleForms k N) :
    aeval y (f.pull A) = aeval (f.map_mem2 y) A := aeval_bind₁ _ _ _
theorem pull_is_homogeneous {A : ArithmeticCompatibleForms k N} {m : ℕ} (h : A.IsHomogeneous m) : (f.pull A).IsHomogeneous (f.d * m) :=
  h.aeval f.F f.hom

def one2 (k : Type) [Field k] (N : ℕ) : HomogeneousSelfMap k N where
  F := X
  d := 1
  d_pos := one_pos
  hom := isHomogeneous_X k
  hSolutions y h := funext fun i => by simpa using h i

def comp2 : HomogeneousSelfMap k N where
  F i := f.pull (g.F i)
  d := f.d * g.d
  d_pos := mul_pos f.d_pos g.d_pos
  hom i := f.pull_is_homogeneous (g.hom i)
  hSolutions y h := f.hSolutions y fun i => congrFun (g.hSolutions (f.map_mem2 y) fun j => (f.aeval_pull y (g.F j)).symm.trans (h j)) i

def pow : ℕ → HomogeneousSelfMap k N
  | 0 => one2 k N
  | n + 1 => (pow n).comp2 f

theorem ext3 {f g : HomogeneousSelfMap k N} (h : f.F = g.F) (h' : f.d = g.d) : f = g := by
  cases f; cases g; simp_all

theorem comp_coordinate (i : Fin (N + 1)) : (f.comp2 g).F i = f.pull (g.F i) := rfl

theorem comp_degree : (f.comp2 g).d = f.d * g.d := rfl

theorem pow_succ2 (n : ℕ) : f.pow (n + 1) = (f.pow n).comp2 f := rfl

theorem pow_zero2 : f.pow 0 = one2 k N := rfl

theorem pull_X (i : Fin (N + 1)) : f.pull (X i) = f.F i := bind₁_X_right _ _

theorem one_pull (A : ArithmeticCompatibleForms k N) : (one2 k N).pull A = A := AlgHom.congr_fun bind₁_X_left A

theorem pderiv_pull_aux (A : ArithmeticCompatibleForms k N) (j : Fin (N + 1)) :
    pderiv j (f.pull A) = ∑ i, f.pull (pderiv i A) * pderiv j (f.F i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_mul, pderiv_mul, hp, pull_X, map_add, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single s]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm]; simp
      · simp

@[simp] theorem pow_degree (n : ℕ) : (f.pow n).d = f.d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem comp_pull (A : ArithmeticCompatibleForms k N) : (f.comp2 g).pull A = f.pull (g.pull A) := (bind₁_bind₁ g.F f.F A).symm

theorem comp_eval2 {L : Type} [CommRing L] [Algebra k L] (y : Fin (N + 1) → L) :
    (f.comp2 g).map_mem2 y = g.map_mem2 (f.map_mem2 y) := funext fun _ => f.aeval_pull y _

theorem pow_add2 (m n : ℕ) : f.pow (m + n) = (f.pow m).comp2 (f.pow n) := by
  induction n with
  | zero => exact ext3 (funext fun i => (pull_X _ i).symm) (mul_one _).symm
  | succ n ih =>
    rw [← add_assoc, pow_succ2, pow_succ2, ih]
    exact ext3 (funext fun i => by simp only [comp_coordinate, comp_pull])
      (by simp only [comp_degree, mul_assoc])

@[simp] theorem pow_one2 : f.pow 1 = f := ext3 (funext fun i => by rw [pow_succ2, pow_zero2, comp_coordinate, one_pull])
  (by rw [pow_degree, _root_.pow_one])

@[simp] theorem pow_zero_pull (A : ArithmeticCompatibleForms k N) : (f.pow 0).pull A = A := one_pull A

theorem pow_eval_eq_iterate {L : Type} [CommRing L] [Algebra k L] (n : ℕ) (y : Fin (N + 1) → L) : (f.pow n).map_mem2 y = f.map_mem2^[n] y := by
  induction n with
  | zero => funext i; simp only [pow_zero2, map_mem2, one2, aeval_X, Function.iterate_zero, id]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact comp_eval2 _ _ _

theorem eval_smul2 {L : Type} [CommRing L] [Algebra k L] (c : L) (y : Fin (N + 1) → L) :
    f.map_mem2 (c • y) = c ^ f.d • f.map_mem2 y := funext fun i => aeval_smul_of_is_homogeneous (f.hom i) c y

theorem comp_jacobian_det : (f.comp2 g).base_scale_input = f.pull g.base_scale_input * f.base_scale_input := by
  unfold base_scale_input
  rw [AlgHom.map_det, ← Matrix.det_mul]
  congr 1
  ext1 i j
  rw [Matrix.mul_apply]
  exact f.pderiv_pull_aux _ j

theorem pow_jacobian_det (n : ℕ) : (f.pow n).base_scale_input = ∏ s ∈ Finset.range n, (f.pow s).pull f.base_scale_input := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, base_scale_input, ← Matrix.det_one (n := Fin (N + 1))]
    congr 1
    ext1 i j
    simp [pow, one2, Matrix.one_apply, Pi.single_apply]
  | succ n ih => rw [Finset.prod_range_succ, ← ih, mul_comm]; exact comp_jacobian_det _ _

theorem jacobian_det_is_homogeneous : f.base_scale_input.IsHomogeneous ((N + 1) * (f.d - 1)) := by
  rw [base_scale_input, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (C : k →+* ArithmeticCompatibleForms k N)]
  refine IsHomogeneous.C_mul ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => pderiv i (f.F (σ i))) (fun _ => f.d - 1)
    fun i _ => (f.hom _).pderiv

theorem pderiv_pull (A : ArithmeticCompatibleForms k N) (j : Fin (N + 1)) :
    pderiv j (f.pull A) = ∑ i, f.pull (pderiv i A) * pderiv j (f.F i) := f.pderiv_pull_aux A j


variable [IsAlgClosed k]
theorem eval_ne_zero {L : Type} [Field L] [Algebra k L] {y : Fin (N + 1) → L} (hy : y ≠ 0) : f.map_mem2 y ≠ 0 := by
  obtain ⟨M, q, -, hq⟩ := exists_homogeneous_power_identity f.F f.d f.hom f.hSolutions
  refine fun h0 => hy (funext fun s => ?_)
  have h1 := congrArg (aeval y) (hq s)
  have h2 : ∀ i, aeval y (f.F i) = 0 := congrFun h0
  simp only [map_sum, map_mul, h2, mul_zero, Finset.sum_const_zero, map_pow, aeval_X] at h1
  exact eq_zero_of_pow_eq_zero h1.symm

theorem finite_over_pull_range : Module.Finite f.pull.range (ArithmeticCompatibleForms k N) := by
  classical
  obtain ⟨M, q, hq, hq'⟩ := exists_homogeneous_power_identity f.F f.d f.hom f.hSolutions
  let b : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => M + f.d
  let T := Submodule.span f.pull.range ((fun m => (monomial m 1 : ArithmeticCompatibleForms k N)) '' Set.Icc 0 b)
  have key : ∀ (n : ℕ) (A : ArithmeticCompatibleForms k N), A.IsHomogeneous n → A ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hA
    rw [A.as_sum]
    refine T.sum_mem fun m hm => ?_
    have h1 : m.degree = n := by_contra fun h => mem_support_iff.1 hm (hA.coeff_eq_zero h)
    rw [← mul_one (A.coeff m), ← C_mul_monomial]
    refine T.smul_mem (⟨C (A.coeff m), algebraMap_mem _ _⟩ : f.pull.range) ?_
    by_cases hb : m ≤ b
    · exact Submodule.subset_span ⟨m, ⟨bot_le, hb⟩, rfl⟩
    obtain ⟨s, hs⟩ := not_forall.1 hb
    obtain ⟨m', rfl⟩ := exists_add_of_le
      (Finsupp.single_le_iff.2 (not_le.1 hs).le : Finsupp.single s (M + f.d) ≤ m)
    rw [monomial_single_add, ← hq', Finset.sum_mul]
    refine T.sum_mem fun i _ => ?_
    rw [mul_comm (q s i), mul_assoc]
    refine T.smul_mem (⟨f.F i, X i, f.pull_X i⟩ : f.pull.range)
      (ih _ ?_ _ ((hq s i).mul (isHomogeneous_monomial 1 rfl)))
    have := f.d_pos
    rw [map_add, Finsupp.degree_single] at h1
    omega
  refine ⟨Submodule.fg_def.2 ⟨_, (Set.finite_Icc 0 b).image fun m => (monomial m 1 : ArithmeticCompatibleForms k N),
    eq_top_iff.2 fun A _ => ?_⟩⟩
  rw [← sum_homogeneousComponent A]
  exact T.sum_mem fun i _ => key i _ (homogeneousComponent_isHomogeneous _ _)

theorem eq_zero_of_derivation_ne_zero {k A : Type} [CommRing k] [CommRing A] [IsDomain A] [CharZero A] [Algebra k A]
    (D : Derivation k A A) {x : A} (hx : D x ≠ 0) (n : ℕ) : ∀ p : Polynomial A, p.natDegree ≤ n →
      (∀ i, D (p.coeff i) = 0) → p.eval x = 0 → p = 0 := by
  have h0 : ∀ p : Polynomial A, p.natDegree = 0 → p.eval x = 0 → p = 0 := fun p h1 h2 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1] at h2 ⊢
    rw [Polynomial.eval_C] at h2
    rw [h2, Polynomial.C_0]
  induction n with
  | zero => exact fun p h1 _ => h0 p (Nat.le_zero.1 h1)
  | succ n ih =>
    intro p h1 h2 h3
    have h4 : D (p.eval x) = p.derivative.eval x * D x := by
      rw [Polynomial.derivative_eval, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, map_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp [h2, mul_assoc]
    rw [h3, map_zero] at h4
    refine h0 p (Polynomial.derivative_eq_zero.1 (ih _ ?_ (fun i => ?_)
      ((mul_eq_zero.1 h4.symm).resolve_right hx))) h3
    · have := Polynomial.natDegree_derivative_le p
      omega
    · simp [Polynomial.coeff_derivative, h2]

theorem pull_is_integral : f.pull.toRingHom.IsIntegral := by
  have := f.finite_over_pull_range
  exact RingHom.IsIntegral.trans f.pull.rangeRestrict.toRingHom (algebraMap f.pull.range (ArithmeticCompatibleForms k N))
    (RingHom.isIntegral_of_surjective _ f.pull.rangeRestrict_surjective)
    (algebraMap_isIntegral_iff.2 inferInstance)

theorem pull_injective : Function.Injective f.pull := by
  have h1 : Algebra.IsAlgebraic f.pull.range (ArithmeticCompatibleForms k N) := have := f.finite_over_pull_range; inferInstance
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range f.F)) (ArithmeticCompatibleForms k N) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact h1
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k f.F
    (by rw [trdeg_of_isDomain, Cardinal.lift_id])).1

theorem pull_form_and_total_degree {A : ArithmeticCompatibleForms k N} (hA : CoordDual A) : CoordDual (f.pull A) ∧ (f.pull A).totalDegree = f.d * A.totalDegree := CoordDual.of_homogeneous_ne_zero (f.pull_is_homogeneous hA.2) ((map_ne_zero_iff _ f.pull_injective).2 hA.1)

theorem jacobian_det_ne_zero2 [CharZero k] : f.base_scale_input ≠ 0 := by
  intro h0
  obtain ⟨v, hWitness, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let D : Derivation k (ArithmeticCompatibleForms k N) (ArithmeticCompatibleForms k N) := mkDerivation k v
  have hD : ∀ A, D A = ∑ j, pderiv j A * v j := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p s hp =>
      rw [Derivation.leibniz, hp, mkDerivation_X]
      simp only [pderiv_mul, add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single s]
        · simp
        · intro i _ hi
          rw [pderiv_X_of_ne hi.symm]; simp
        · simp
  have h2 : ∀ A, D (f.pull A) = 0 := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C a => simp [pull]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p s hp =>
      have h3 : D (f.F s) = 0 := (hD _).trans (congrFun h1 s)
      rw [map_mul, Derivation.leibniz, hp, pull_X, h3]; simp
  refine hWitness (funext fun j => by_contra fun hj => ?_)
  obtain ⟨p, hp, hp'⟩ := f.pull_is_integral (X j)
  exact (hp.map f.pull.toRingHom).ne_zero (eq_zero_of_derivation_ne_zero D (x := X j) (by rwa [mkDerivation_X]) _ _ le_rfl
    (fun i => by rw [Polynomial.coeff_map]; exact h2 _) (by rwa [Polynomial.eval_map]))

theorem exists_coord_dual_dvd_pull {A : ArithmeticCompatibleForms k N} (hA : CoordDual A) : ∃ U, CoordDual U ∧ A ∣ f.pull U := by
  have h1 : Algebra.IsAlgebraic f.pull.range (ArithmeticCompatibleForms k N) := have := f.finite_over_pull_range; inferInstance
  obtain ⟨⟨_, U, rfl⟩, hr, h2⟩ := (h1.isAlgebraic A).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hA.1)
  obtain ⟨n, hn, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ Finset.range (U.totalDegree + 1),
    homogeneousComponent i U ≠ 0 by
      rw [sum_homogeneousComponent]; rintro rfl; exact hr (Subtype.ext (map_zero _)))
  refine ⟨_, (CoordDual.of_homogeneous_ne_zero (homogeneousComponent_isHomogeneous n U) h3).1, ?_⟩
  have h4 : A ∣ homogeneousComponent (f.d * n) (f.pull U) := hA.dvd_homogeneous_component h2 _
  rw [← sum_homogeneousComponent U, map_sum, map_sum, Finset.sum_eq_single_of_mem n hn fun i _ hi => by
    rw [homogeneousComponent_of_mem (f.pull_is_homogeneous (homogeneousComponent_isHomogeneous i U)),
      if_neg fun h => hi (Nat.eq_of_mul_eq_mul_left f.d_pos h).symm],
    homogeneousComponent_of_mem (f.pull_is_homogeneous (homogeneousComponent_isHomogeneous n U)),
    if_pos rfl] at h4
  exact h4

end HomogeneousSelfMap

end
end E291425
