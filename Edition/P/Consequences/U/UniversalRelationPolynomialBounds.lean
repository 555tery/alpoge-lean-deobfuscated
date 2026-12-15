/- Reading edition
Constructs a universal integer polynomial for substitutions by linear forms and bounds the
resulting relation polynomial’s degree and the algebraic sizes of its coefficients.
-/

module
public import P.Consequences.R.RelationPolynomialIteratedBounds
public import P.Consequences.A.AlgebraicSizeOfPolynomialRoots

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace RelationPolynomialBounds
open MvPolynomial ArithmeticCore.V.Vojta

variable {E ι : Type} [Field E] {r : ℕ}

abbrev RelationParameterIndex (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def incidenceValues (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : RelationParameterIndex r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def specialise2 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ RelationParameterIndex r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (incidenceValues ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (RelationParameterIndex r ι)).toRingEquiv.toRingHom

theorem specialize_coefficients_X_left (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    specialise2 ℓ P (X (.inl i)) = X i := by
  simp [specialise2, sumAlgEquiv_X_inl]

theorem specialize_coefficients_X_right (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : RelationParameterIndex r ι) :
    specialise2 ℓ P (X (.inr a)) = C (incidenceValues ℓ P a) := by
  simp [specialise2, sumAlgEquiv_X_inr]

variable [Fintype ι]

def universalLinearForm (j : Fin r) : MvPolynomial (ι ⊕ RelationParameterIndex r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def weightedLinearForm (t : ι → ℕ) : MvPolynomial (ι ⊕ RelationParameterIndex r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ RelationParameterIndex r ι) ℤ) * X (.inl i)

def universalRelation (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ RelationParameterIndex r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universalLinearForm j ^ α j) * weightedLinearForm t ^ k

theorem relation_poly_eq_sum (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    linearFormSubstitution ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, tripleForm ℓ j ^ α j) * weightedLinearForm2 t ^ k := by
  rw [linearFormSubstitution, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem specialize_universal_polynomial (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    specialise2 ℓ P (universalRelation P t) = linearFormSubstitution ℓ P t := by
  have hf : ∀ j, specialise2 ℓ P (universalLinearForm j) = tripleForm ℓ j := fun j => by
    simp [universalLinearForm, tripleForm, specialize_coefficients_X_left, specialize_coefficients_X_right, incidenceValues]
  have hg : specialise2 ℓ P (weightedLinearForm t) = weightedLinearForm2 t := by
    simp [weightedLinearForm, weightedLinearForm2, specialize_coefficients_X_left]
  rw [relation_poly_eq_sum]
  simp only [universalRelation, map_sum, map_mul, map_prod, map_pow, specialize_coefficients_X_right, hf, hg]
  rfl

theorem relation_coeff_eq_aeval (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (linearFormSubstitution ℓ P t).coeff β =
      aeval (incidenceValues ℓ P) ((sumAlgEquiv ℤ ι (RelationParameterIndex r ι) (universalRelation P t)).coeff β) := by
  rw [← specialize_universal_polynomial]
  exact coeff_map _ _ _

private theorem exponent_le_totalDegree {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem card_support_le_of_total_degree_le4 {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (exponent_le_totalDegree (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (exponent_le_totalDegree (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem bounded_universal_linear_form {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    Bounded2 (m + 2) (universalLinearForm (ι := ι) j) := by
  unfold universalLinearForm
  refine BoundedSpecialisation.bounded_mono91 ?_ (AlgebraicRootSizeReduction.bounded_sum5 Finset.univ _ fun i _ =>
    AlgebraicRootSizeReduction.bounded_mul46 (BoundedSpecialisation.bounded_X _) (BoundedSpecialisation.bounded_X _))
  rw [Finset.card_univ]
  omega

theorem bounded_weighted_linear_form {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    Bounded2 (2 * m + 1) (weightedLinearForm (r := r) t) := by
  unfold weightedLinearForm
  refine BoundedSpecialisation.bounded_mono91 ?_ (AlgebraicRootSizeReduction.bounded_sum5 Finset.univ _ fun i _ =>
    AlgebraicRootSizeReduction.bounded_mul46 (g := m) ?_ (BoundedSpecialisation.bounded_X _))
  · rw [Finset.card_univ]
    omega
  · have h := BoundedSpecialisation.bounded_C (σ := ι ⊕ RelationParameterIndex r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem relation_size_estimate_le_pow (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem bounded_universal_relation {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (hNatDegEq : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    Bounded2 ((m + 2) ^ (m + 4)) (universalRelation P t) := by
  refine BoundedSpecialisation.bounded_mono91 (relation_size_estimate_le_pow m) ?_
  unfold universalRelation
  have hPointwise : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      Bounded2 (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universalLinearForm (ι := ι) j ^ α j) * weightedLinearForm t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have hProdBound : Bounded2 (m * (m * (m + 2))) (∏ j ∈ α.support, universalLinearForm (ι := ι) j ^ α j) := by
      refine BoundedSpecialisation.bounded_mono91 ?_ (BoundedSpecialisation.bounded_finset_prod α.support _ fun j _ =>
        BoundedSpecialisation.bounded_mono91 (Nat.mul_le_mul_right _ ((exponent_le_totalDegree hα j).trans (hPc k)))
          (AlgebraicRootSizeReduction.bounded_pow (bounded_universal_linear_form hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have hInitialBound : Bounded2 (m * (2 * m + 1)) (weightedLinearForm (r := r) t ^ k) :=
      BoundedSpecialisation.bounded_mono91 (Nat.mul_le_mul_right _ hk') (AlgebraicRootSizeReduction.bounded_pow
          (bounded_weighted_linear_form hι ht) k)
    exact AlgebraicRootSizeReduction.bounded_mul46 (AlgebraicRootSizeReduction.bounded_mul46
        (BoundedSpecialisation.bounded_X _) hProdBound) hInitialBound
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      Bounded2 (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, universalLinearForm (ι := ι) j ^ α j) * weightedLinearForm t ^ k) :=
    fun k hk => BoundedSpecialisation.bounded_mono91
      (Nat.add_le_add_left ((card_support_le_of_total_degree_le4 (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (AlgebraicRootSizeReduction.bounded_sum5 _ _ (hPointwise k hk))
  refine BoundedSpecialisation.bounded_mono91 ?_ (AlgebraicRootSizeReduction.bounded_sum5 _ _ hinner)
  rw [Finset.card_range]
  omega

theorem total_degree_linear_form_substitution_le {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hNatDegEq : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (linearFormSubstitution ℓ P t).totalDegree ≤ 2 * m := by
  have hEvalEq6 : ∀ j, (tripleForm ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hInitialBound : (weightedLinearForm2 (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [relation_poly_eq_sum]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, tripleForm ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (hEvalEq6 j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (weightedLinearForm2 t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k hInitialBound).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, BoundedSpecialisation.bounded_mono91 h hb, hH⟩

theorem relation_degree_and_coeff_size {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (B : IndependentParameterField) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (hNatDegEq : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, AlgOfSize2 m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, AlgOfSize2 m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (linearFormSubstitution ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, AlgOfSize2 (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((linearFormSubstitution ℓ P t).coeff β)) := by
  refine ⟨total_degree_linear_form_substitution_le ℓ P t hNatDegEq hPc, fun β => ?_⟩
  have hProductBound3 : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (relation_size_estimate_le_pow m)
  have hw : ∀ v, AlgOfSize2 ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (incidenceValues ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact alg_of_size_mono2 hProductBound3 (hPs k α)
    · exact alg_of_size_mono2 hProductBound3 (hℓ j i)
  refine (hG B _ (RelationParameterIndex r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (RelationParameterIndex r ι)
      (universalRelation P t)).coeff β, 1,
    BoundedSpecialisation.bounded_coeff_sum_alg_equiv6 (bounded_universal_relation hr hι ht hNatDegEq hPc) β, ?_, by simp, ?_⟩
  · simpa using BoundedSpecialisation.bounded_C (σ := RelationParameterIndex r ι) (g :=
      (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, relation_coeff_eq_aeval, ← aeval_algebraMap_apply]
    rfl

end RelationPolynomialBounds
end ArithmeticResults.LogCotangent2
