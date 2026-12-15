/- Reading edition
Sums multiplicities of infinite places above each base place to show that logarithmic
height scales by the number field extension degree.
-/

module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoefficientHeightReduction
open NumberField Height Module

section PrimeUnder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open InfinitePlace in
private lemma lies_over_comap (w : InfinitePlace L) : w.LiesOver (w.comap (algebraMap K L)) :=
  ⟨rfl⟩

open scoped Classical in
open InfinitePlace in
private lemma sum_mult_over_comap (v : InfinitePlace K) :
    ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, w.mult = finrank K L * v.mult := by
  have hMult : ∀ w : InfinitePlace L, w.comap (algebraMap K L) = v →
      w.mult = v.mult * if w.IsUnramified K then 1 else 2 := by
    intro w hw
    by_cases h : w.IsUnramified K
    · rw [if_pos h, mul_one, ← hw, h.eq]
    · rw [if_neg h]
      obtain ⟨hc, hr⟩ := isRamified_iff.1 h
      rw [hw] at hr
      rw [hc.mult_eq_two, hr.mult_eq_one, one_mul]
  have hOver : ∀ w : InfinitePlace L, w.LiesOver v ↔ w.comap (algebraMap K L) = v :=
    fun w => ⟨fun _ => LiesOver.comap_eq w v, fun h => h ▸ lies_over_comap w⟩
  rw [Finset.sum_congr rfl fun w hw => hMult w (Finset.mem_filter.1 hw).2, ← Finset.mul_sum,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    ← unramifedPlacesOver_ncard_add_eq_finrank (L := L) v, mul_comm]
  congr 2
  · rw [unramifiedPlacesOver, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.filter_filter]
    simp only [hOver]
  · rw [ramifiedPlacesOver, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.filter_filter,
      mul_comm]
    simp only [hOver]

open InfinitePlace in
private lemma prod_infinite_place_comap_pow_mult (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun w : InfinitePlace L => w.comap (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2],
    Finset.prod_pow_eq_pow_sum, sum_mult_over_comap, ← pow_mul, mul_comm]

private lemma mul_height_map_integers {ι : Type} [Finite ι] (a : ι → 𝓞 K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight (fun i => (a i : K)) ^ finrank K L := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  set b : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (a i)
  have hab : (fun i => algebraMap K L (a i)) = fun i => (b i : L) := by
    funext i
    rfl
  have hb : b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    simpa [b] using hi
  have hxK : (fun i => (a i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hxL : (fun i => (b i : L)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hinf : ∏ w : InfinitePlace L, (⨆ i, w (b i : L)) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (a i : K)) ^ v.mult) ^ finrank K L := by
    rw [← prod_infinite_place_comap_pow_mult]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
  have hSpanMap : Ideal.span (Set.range b) = (Ideal.span (Set.range a)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : ((Ideal.span (Set.range b)).absNorm : ℝ) =
      ((Ideal.span (Set.range a)).absNorm : ℝ) ^ finrank K L := by
    rw [hSpanMap, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Nat.cast_pow]
  have hK := absNorm_mul_finprod_finitePlace_eq_one ha
  have hL := absNorm_mul_finprod_finitePlace_eq_one hb
  rw [hnorm] at hL
  rw [hab, NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq hxK, hinf, mul_pow]
  congr 1
  rw [eq_inv_of_mul_eq_one_right hL, eq_inv_of_mul_eq_one_right hK, inv_pow]

end PrimeUnder

theorem log_height_algebra_map {K L ι : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Finite ι] (x : ι → K) : logHeight (fun i => algebraMap K L (x i)) = finrank K L * logHeight x := by
  obtain ⟨⟨c, hc⟩, hcx⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose a ha using hcx
  have hc0 : (c : K) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hc
  have hK : mulHeight x = mulHeight (fun i => (a i : K)) := by
    rw [← mulHeight_smul_eq_mulHeight x hc0]
    congr 1
    funext i
    simpa [Algebra.smul_def] using (ha i).symm
  have hL : mulHeight (fun i => algebraMap K L (x i)) = mulHeight (fun i => algebraMap K L (a i)) := by
    rw [← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0)]
    congr 1
    funext i
    simpa [Algebra.smul_def] using congrArg (algebraMap K L) (ha i).symm
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, hL, hK, mul_height_map_integers, Real.log_pow]

end ArithmeticResults.LogCotangent2.CoefficientHeightReduction
