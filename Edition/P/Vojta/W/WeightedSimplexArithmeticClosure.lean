/- Reading edition
Bounds the coefficient ℓ¹ norm under addition, negation and simple monomials, then shows
weighted simplex membership survives sums, differences, products and small quadratic
evaluations with a single cut-weight loss.
-/

module
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.ContactFrameExistenceReduction
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.V.AtlasAssembly.CutWeightBasics
open Fintype (card)

theorem coeff_l1_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  unfold coeffNatAbsSum5
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem coeff_l1_norm_x {σ : Type} (i : σ) : coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold coeffNatAbsSum5
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem coeff_l1_norm_neg {σ : Type} (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (-P) = coeffNatAbsSum5 P := by
  unfold coeffNatAbsSum5
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem coeff_l1_norm_x_mul_x {σ : Type} (i j : σ) : coeffNatAbsSum5 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold coeffNatAbsSum5
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem coeff_l1_norm_sum_x_le_card {ι : Type} [Fintype ι] : coeffNatAbsSum5 (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, coeffNatAbsSum5 (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coeffNatAbsSum5]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := coeff_l1_norm_add_le (X i) (∑ i ∈ s, X i)
      rw [coeff_l1_norm_x] at this
      omega
  simpa using key Finset.univ

theorem le_size4 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem poly_bound_of_degree_and_coeff_l1_norm_le {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hIndexWeightEq : P.totalDegree ≤ b)
    (hnorm : coeffNatAbsSum5 P ≤ b) : Small2 X b P :=
  ⟨hIndexWeightEq, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem poly_bound_mono {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : Small2 X b P) :
    Small2 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem locally_realizable_of_level_increase2 {L' k k' : ℕ} (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hk : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (poly_bound_mono (by have := h.2.2.1; omega) (size_mono12 hk) hs)⟩

variable [CharZero F]

theorem weighted_simplex_sum (hR : GermBasicProperties) (hs : 𝒢.s ≤ a) (hALe17 : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.weightedSimplex X L (t i)) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs hALe17 hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (poly_bound_of_degree_and_coeff_l1_norm_le hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := two_le_size5 L; omega))
      (coeff_l1_norm_sum_x_le_card.trans (hι.trans (hALe17.trans (le_size4 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem weighted_aeval_quadratic (hR : GermBasicProperties) (hs : 𝒢.s ≤ a) (hALe17 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (hIndexWeightEq : P.totalDegree ≤ 2) (hnorm : coeffNatAbsSum5 P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.weightedSimplex X L x)
    (hy : 𝒢.weightedSimplex X L y) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs hALe17 hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (poly_bound_of_degree_and_coeff_l1_norm_le hX (hIndexWeightEq.trans (two_le_size5 L)) (hnorm.trans (two_le_size5 L)))

theorem weighted_simplex_sub (hR : GermBasicProperties) (hs : 𝒢.s ≤ a) (hALe17 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.weightedSimplex X L x) (hy : 𝒢.weightedSimplex X L y) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (x - y) := by
  have h := weighted_aeval_quadratic hR hs hALe17 hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((coeff_l1_norm_add_le _ _).trans (by simp [coeff_l1_norm_x, coeff_l1_norm_neg])) hx hy
  simpa [sub_eq_add_neg] using h

theorem weighted_simplex_mul2 (hR : GermBasicProperties) (hs : 𝒢.s ≤ a) (hALe17 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.weightedSimplex X L x) (hy : 𝒢.weightedSimplex X L y) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (x * y) := by
  have h := weighted_aeval_quadratic hR hs hALe17 hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [coeff_l1_norm_x_mul_x]; omega)
    hx hy
  simpa using h

end ArithmeticCore.V.AtlasAssembly.ContactFrameExistenceReduction
