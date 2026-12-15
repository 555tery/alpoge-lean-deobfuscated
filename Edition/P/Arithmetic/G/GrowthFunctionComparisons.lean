/- Reading edition
Proves monotonicity of size and height bound properties in the growth function, plus
elementary power comparisons, and combines them to show the explicit growth function
satisfies the required hypotheses.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Arithmetic.P.PairHeightTransferPreliminaries

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
    ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2)

private theorem ht_nonneg {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmeticSizeBounds_mono {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : Size2.ArithmeticSizeBounds G) :
    Size2.ArithmeticSizeBounds G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG E g x y hx hy
  exact ⟨alg_of_size_mono2 (h g) h1, alg_of_size_mono2 (h g) h2, alg_of_size_mono2 (h g) h3, alg_of_size_mono2 (h g) h4,
    fun i => alg_of_size_mono2 (h g) (h5 i), fun m hm => alg_of_size_mono2 (h g) (h6 m hm)⟩

private theorem fieldBounds_mono {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : AlgSizeClosureProperties a G z) : AlgSizeClosureProperties a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact alg_of_size_mono2 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact alg_of_size_mono2 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact alg_of_size_mono2 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact alg_of_size_mono2 (h g) (hG.deriv g D x h1 h2)

private theorem implicitDerivativeHeightBound_mono {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : Lang2.ImplicitDerivativeHeightBound G) :
    Lang2.ImplicitDerivativeHeightBound G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg (w l))

private theorem quotientHeightBound_mono {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : QuotientHeightBound G) : QuotientHeightBound G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg (w l))

private theorem growth_monotone (a : ℕ) : Monotone (card_weightLevel_sqrt_growth a) := fun b b' h => by
  unfold card_weightLevel_sqrt_growth
  exact Nat.pow_le_pow_left (by omega) _

private theorem pow_le_growth5 (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ card_weightLevel_sqrt_growth a b := by
  unfold card_weightLevel_sqrt_growth
  exact Nat.pow_le_pow_right (by omega) hk

private theorem two_pow_le_of_linear_bound (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem le_growth30 (a b : ℕ) : b ≤ card_weightLevel_sqrt_growth a b :=
  (Nat.le_add_right b 2).trans (by simpa using pow_le_growth5 a b (k := 1) Nat.one_le_two_pow)

private theorem growth_le_iterate2 (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : card_weightLevel_sqrt_growth a b ≤
    (card_weightLevel_sqrt_growth a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => le_growth30 a x) j (card_weightLevel_sqrt_growth a b)

private theorem pow_four_le_growth (a b : ℕ) : (a + b + 2) ^ 4 ≤ card_weightLevel_sqrt_growth a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have e3 : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (two_pow_le_of_linear_bound a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ card_weightLevel_sqrt_growth a b := pow_le_growth5 a b e3

private theorem pow_two_hundred_le_growth (a b : ℕ) : (b + 2) ^ 200 ≤ card_weightLevel_sqrt_growth a b :=
  pow_le_growth5 a b ((by norm_num : 200 ≤ 2 ^ 8).trans (two_pow_le_of_linear_bound a (by omega)))

private theorem baseGrowth_iterate_le_growth (hF : FourPointHypotheses.GrowthIterationProperties) (a b : ℕ) :
    (FourPointHypotheses.baseGrowth 0)^[9] b ≤ card_weightLevel_sqrt_growth a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (pow_le_growth5 a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := two_pow_le_of_linear_bound a (by omega)

theorem growth_satisfies_hypotheses : EffectiveTranscendence.ShiftChainConditionReduction2 := by
  intro hF hMAux8 hGEstimate hR hQ a i hi
  have hle := growth_le_iterate2 a hi
  refine ⟨(growth_monotone a).iterate i, fun b => (pow_four_le_growth a b).trans (hle b),
    arithmeticSizeBounds_mono (fun g => (pow_two_hundred_le_growth a g).trans (hle g)) hMAux8, ?_,
    implicitDerivativeHeightBound_mono (fun g => (baseGrowth_iterate_le_growth hF a g).trans (hle g)) hR,
    quotientHeightBound_mono (fun g => (baseGrowth_iterate_le_growth hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact fieldBounds_mono hle (hGEstimate a K n z hz hn)

end ArithmeticCore.EffectiveTranscendence
