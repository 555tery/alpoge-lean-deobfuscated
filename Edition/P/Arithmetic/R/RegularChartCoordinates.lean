/- Reading edition
Defines chart coordinates indexed by pairs of coordinates and a bit, given by ratios or
one plus ratios, and proves each has bounded quotient size.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
open StatementData MvPolynomial ArithmeticCore.V.Vojta

def chartIndexEquiv (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def chartCoord (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((chartIndexEquiv P.M).symm l).1 : ℕ) : P.K) +
    P.x ((chartIndexEquiv P.M).symm l).2.2 / P.x ((chartIndexEquiv P.M).symm l).2.1

private theorem sum_coeff_nat_abs_add_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem sum_coeff_nat_abs_X {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem bounded_X {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [sum_coeff_nat_abs_X]; exact Nat.one_le_two_pow⟩

private theorem bounded_X_add_X {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    Bounded2 g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (sum_coeff_nat_abs_add_le _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [sum_coeff_nat_abs_X, sum_coeff_nat_abs_X]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem chartCoord_ratio (P : Pair) (b i : Fin (P.M + 1)) :
    chartCoord P (chartIndexEquiv P.M (0, b, i)) = P.x i / P.x b := by
  simp [chartCoord]

theorem chartCoord_one_add_ratio (P : Pair) (b i : Fin (P.M + 1)) :
    chartCoord P (chartIndexEquiv P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [chartCoord]

theorem chartCoord_quot_of_size (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    QuotOfSize2 (2 * (P.M + 1) ^ 2) P.x (chartCoord P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (chartIndexEquiv P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, bounded_X hg i, bounded_X hg b, hb, ?_⟩
    rw [chartCoord_ratio, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, bounded_X_add_X hg b i, bounded_X hg b, hb, ?_⟩
    rw [chartCoord_one_add_ratio, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
