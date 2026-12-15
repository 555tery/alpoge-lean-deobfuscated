/- Reading edition
Bounds degrees and coefficient norms of partial derivatives and applies the chain rule to
a polynomial relation to control the algebraic size of a derivative.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

public section

namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun _ _ ha ↦ by simp [notMem_support_iff.mp ha]

private theorem coeff_norm_add_le5 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset support_add, coeff_norm_eq_sum_of_support_subset Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_norm_sum_le6 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) :=
  Finset.le_sum_of_subadditive coeffNorm (by simp [coeffNorm]) coeff_norm_add_le5 s f

private theorem coeff_norm_monomial {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    coeffNorm (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [coeffNorm, support_monomial, hc]

private theorem coeff_norm_neg3 {σ : Type} (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm]

private theorem coeff_norm_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (j : σ) :
    coeffNorm (P * X j) = coeffNorm P := by
  simp [coeffNorm, Finset.sum_map]

private theorem coeff_norm_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coeffNorm (rename f P) = coeffNorm P := by
  classical
  rw [coeffNorm, support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simp [coeffNorm, coeff_rename_mapDomain f hf]

private theorem pderiv_degree_and_coeff_norm_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree ∧
      coeffNorm (pderiv i P) ≤ P.totalDegree * coeffNorm P := by
  have hP : pderiv i P = ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ pderiv_monomial
  rw [hP]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_),
    (coeff_norm_sum_le6 _ _).trans ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree ha))
  · rw [coeffNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [coeff_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem derivation_aeval_eq_sum_pderiv18 {σ K : Type} [Fintype σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (v : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have hSumExpand : ∑ j, aeval v p * aeval v ((Pi.single j 1 : σ → MvPolynomial σ ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ n) h)]
      simp
    rw [hSumExpand, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem bounded_mono78 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  let ⟨H, hH, hb, hz⟩ := hx
  ⟨H, hH, bounded_mono78 h hb, hz⟩

private theorem self_lt_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem derivation_bound_of_relation_estimates : DerivationBoundOfSimpleRelation := by
  intro G G' hL hA hR hS E g D x hy hx
  obtain ⟨hτ, -, hyProp⟩ := hy
  obtain ⟨P, hPb, hP0, hPx⟩ := hS E g x hx
  have hPowBound19 : coeffNorm P ≤ 2 ^ G g := hPb.2
  set N := G g
  set v : Option E.τ → E.K := fun o ↦ o.elim x E.y
  have hchain := derivation_aeval_eq_sum_pderiv18 D v P
  rw [hP0, D.map_zero, Fintype.sum_option] at hchain
  have hvNone : v none = x := rfl
  have hvs : ∀ i, v (some i) = E.y i := fun _ ↦ rfl
  simp only [hvNone, hvs] at hchain
  have hgLeN : g ≤ N := (self_lt_growth3 hL.1 g).le
  have hN2 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
  have hNPos : 1 ≤ N := by
    have := self_lt_growth3 hL.1 g
    omega
  set b : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P) with hb
  set a : MvPolynomial (Option E.τ ⊕ E.τ) ℤ :=
    -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i) with ha
  set w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i ↦ D (E.y i) with hw
  have hcoeff : ∀ o, coeffNorm (pderiv o P) ≤ 2 ^ N * 2 ^ N := fun o ↦
    (pderiv_degree_and_coeff_norm_le P o).2.trans (Nat.mul_le_mul (hPb.1.trans hN2) hPowBound19)
  have hbBounded : Bounded2 (3 * N) b := by
    refine ⟨(totalDegree_rename_le _ _).trans ((pderiv_degree_and_coeff_norm_le P none).1.trans
      (hPb.1.trans (by omega))), ?_⟩
    change coeffNorm b ≤ _
    rw [hb, coeff_norm_rename Sum.inl_injective]
    refine (hcoeff none).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have haBounded : Bounded2 (3 * N) a := by
    refine ⟨?_, ?_⟩
    · rw [ha, totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : Option E.τ → Option E.τ ⊕ E.τ)
        (pderiv (some i) P)).trans
        ((pderiv_degree_and_coeff_norm_le P (some i)).1.trans hPb.1)
      omega
    · change coeffNorm a ≤ _
      rw [ha, coeff_norm_neg3]
      refine (coeff_norm_sum_le6 _ _).trans ?_
      simp only [coeff_norm_mul_X, coeff_norm_rename Sum.inl_injective]
      refine (Finset.sum_le_sum fun i _ ↦ hcoeff (some i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, show 3 * N = N + N + N by ring,
        pow_add, pow_add]
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ ((hτ.trans hgLeN).trans hN2)
  have hwB : ∀ l, AlgOfSize2 (3 * N) E.y (w l)
    | .inl none => alg_of_size_mono2 (by omega) hx
    | .inl (some i) => alg_of_size_mono2 (by omega) ((hA E g x x hx hx).2.2.2.2.1 i)
    | .inr i => alg_of_size_mono2 (by omega) (hyProp i)
  have hq : QuotOfSize2 (3 * N) w (D x) := by
    refine ⟨a, b, haBounded, hbBounded, ?_, ?_⟩
    · simpa [hb, hw, aeval_rename, Sum.elim_comp_inl] using hPx
    · simp only [ha, hb, hw, map_neg, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl,
        Sum.elim_inr]
      linear_combination -hchain
  refine alg_of_size_mono2 ?_ ((hR E (3 * N) _).1 w (D x) hwB hq)
  have hIdLeG : id ≤ G := fun b' ↦ (self_lt_growth3 hL.1 b').le
  have hThreeNLe : 3 * N ≤ G N := by
    have h1 := Nat.pow_le_pow_right (n := N + 2) (by omega) (show 2 ≤ N + 2 by omega)
    have h2 := hL.1.2 N
    nlinarith
  calc G (3 * N) ≤ G^[3] g := hL.1.1 hThreeNLe
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hIdLeG (by norm_num) g
    _ ≤ G' g := hL.2 g

end ArithmeticCore.V.Vojta.Size2
