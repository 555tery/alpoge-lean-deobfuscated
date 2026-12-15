/- Reading edition
Shows each coordinate T, 1+T and 1+T⁻¹ is algebraic of size two via explicit small integer
polynomials, yielding a representing finite set of size 4g+2 containing the given nonzero
elements.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements

@[expose] public section

namespace ArithmeticCore.V.Main7.stages2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7

private lemma coeffNorm_eq_sum_of_support_subset6 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private lemma coeffNorm_add_le5 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeffNorm_eq_sum_of_support_subset6 (P + Q) support_add,
    coeffNorm_eq_sum_of_support_subset6 P Finset.subset_union_left,
    coeffNorm_eq_sum_of_support_subset6 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
  exact Int.natAbs_add_le _ _

private lemma coeff_abs_sum_monomial2 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with hc
  · simp [hc]
  · simp

private lemma alg_of_size_two_of_small_poly {τ K : Type} [CommRing K] (y : τ → K) (x : K)
    (H : MvPolynomial (Option τ) ℤ) (h0 : H ≠ 0) (hd : H.totalDegree ≤ 2)
    (hs : ∑ a ∈ H.support, (H.coeff a).natAbs ≤ 4)
    (hx : aeval (fun o : Option τ => o.elim x y) H = 0) : AlgOfSize2 2 y x :=
  ⟨H, h0, ⟨hd, by simpa using hs⟩, hx⟩

private lemma algOfSize_mono8 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hx⟩ := h
  exact ⟨H, h0, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right two_pos hg)⟩, hx⟩

private lemma alg_of_size_two_var {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    AlgOfSize2 2 y (y t) := by
  classical
  refine alg_of_size_two_of_small_poly y (y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff (Finsupp.single none 1)) h
    simp [coeff_monomial, Finsupp.single_eq_single_iff] at this
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (coeffNorm_add_le5 _ _).trans ?_
    rw [coeff_abs_sum_monomial2, coeff_abs_sum_monomial2]
    norm_num
  · simp [aeval_monomial]

private lemma alg_of_size_two_one_add_var {τ K : Type} [CommRing K] (y : τ → K) (t : τ) :
    AlgOfSize2 2 y (1 + y t) := by
  classical
  refine alg_of_size_two_of_small_poly y (1 + y t)
    (monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some t) 1) (-1) +
      monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · refine (coeffNorm_add_le5 _ _).trans ?_
    refine (Nat.add_le_add_right (coeffNorm_add_le5 _ _) _).trans ?_
    rw [coeff_abs_sum_monomial2, coeff_abs_sum_monomial2, coeff_abs_sum_monomial2]
    norm_num
  · simp [aeval_monomial]

private lemma alg_of_size_two_one_add_inv {τ K : Type} [Field K] (y : τ → K) (t : τ) (ht : y t ≠ 0) :
    AlgOfSize2 2 y (1 + (y t)⁻¹) := by
  classical
  refine alg_of_size_two_of_small_poly y (1 + (y t)⁻¹)
    (monomial (Finsupp.single none 1 + Finsupp.single (some t) 1) 1 +
      monomial (Finsupp.single (some t) 1) (-1) + monomial 0 (-1)) ?_ ?_ ?_ ?_
  · intro h
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.coeff 0) h
    simp [coeff_monomial] at this
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
      refine (totalDegree_monomial_le _ _).trans ?_
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    · simp
    · simp
  · refine (coeffNorm_add_le5 _ _).trans ?_
    refine (Nat.add_le_add_right (coeffNorm_add_le5 _ _) _).trans ?_
    rw [coeff_abs_sum_monomial2, coeff_abs_sum_monomial2, coeff_abs_sum_monomial2]
    norm_num
  · simp [aeval_monomial, Finsupp.prod_add_index', pow_add]
    field_simp
    ring

theorem represents_few_optimal_holds : ExistsRepresentingFamily := by
  classical
  intro X g S hX hS
  have hsg : X.s ≤ g := by
    have := hX.card_le
    omega
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have hd := X.dual i i
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [h] at hd
  have hy : ∀ i, X.y (Sum.inr i) = X.T i := fun i => rfl
  let Φ : Finset X.K := S.filter (· ≠ 0) ∪ (Finset.univ.image X.T ∪
    Finset.univ.image (fun i => 1 + X.T i) ∪ Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
  have hcard : Φ.card ≤ 4 * g + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := (Finset.card_filter_le S (· ≠ 0)).trans hS.1
    have h2 := Finset.card_union_le (Finset.univ.image X.T ∪
      Finset.univ.image (fun i => 1 + X.T i)) (Finset.univ.image (fun i => 1 + (X.T i)⁻¹))
    have h3 := Finset.card_union_le (Finset.univ.image X.T)
      (Finset.univ.image (fun i => 1 + X.T i))
    have h4 := (Finset.card_image_le (s := Finset.univ) (f := X.T)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have h5 := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + X.T i)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    have h6 := (Finset.card_image_le (s := Finset.univ) (f := fun i => 1 + (X.T i)⁻¹)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin X.s))
    omega
  have hle : 2 ≤ 4 * g + 2 := by omega
  have hsize : ∀ f ∈ Φ, AlgOfSize2 (4 * g + 2) X.y f := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨hMapLe2, -⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact algOfSize_mono8 (hS.2 f hMapLe2) (by omega)
    · rw [← hy]; exact algOfSize_mono8 (alg_of_size_two_var _ _) hle
    · rw [← hy]; exact algOfSize_mono8 (alg_of_size_two_one_add_var _ _) hle
    · rw [← hy]
      exact algOfSize_mono8 (alg_of_size_two_one_add_inv _ _ (by rw [hy]; exact (hT i).1)) hle
  have hNonzero : ∀ f ∈ Φ, f ≠ 0 := by
    intro f hf
    simp only [Φ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨-, hfNeZero2⟩ | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hfNeZero2
    · exact (hT i).1
    · intro h
      exact (hT i).2 (eq_neg_of_add_eq_zero_right h)
    · intro h
      apply (hT i).2
      have h' : (X.T i)⁻¹ = -1 := eq_neg_of_add_eq_zero_right h
      rw [← inv_inv (X.T i), h', inv_neg, inv_one]
  refine ⟨Φ, ⟨⟨hcard, hsize⟩, hNonzero, fun i => ?_⟩, fun f hf hfNeZero2 => ?_⟩
  · simp [Φ]
  · simp [Φ, hf, hfNeZero2]

end ArithmeticCore.V.Main7.stages2
