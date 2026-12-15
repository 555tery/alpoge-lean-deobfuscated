/- Reading edition
Establishes chart factor compatibility with ring maps, inverse evaluations at distinct
points, affine coordinate formulas, and membership in polynomial level two.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem map_chart_factor2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (chartFactor r T i j l).map f = chartFactor (f ∘ r) T i j l := by
  unfold chartFactor
  split_ifs <;> simp

private theorem eval_chart_factor_mul_ratio_eq_one {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (chartFactor (differenceRatio a) T i j l').eval (differenceRatio a (l, i, j, i)) *
      (if l' ∈ T then differenceRatio a (j, i, l, l') else differenceRatio a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold chartFactor
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, differenceRatio]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, differenceRatio]
    field_simp
    ring

private theorem aeval_chart_factor_affine {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (chartFactor (differenceRatio a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold chartFactor
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, differenceRatio, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, differenceRatio, map_div₀]
    field_simp
    ring

private theorem linear_poly_mem_level_two {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ polynomialLevel F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem chart_factor_mem_level_two {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AlgebraFiltration k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (hBounds2 : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    chartFactor r T i j l ∈ polynomialLevel F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold chartFactor
  split_ifs with h
  · convert linear_poly_mem_level_two F (F.mono (by norm_num) (neg_mem (hBounds2 h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert linear_poly_mem_level_two F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem chart_factor_laws : chartFactorProperties :=
  fun _ _ _ => ⟨fun _ _ _ _ => map_chart_factor2, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    eval_chart_factor_mul_ratio_eq_one ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    aeval_chart_factor_affine t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ hBounds2 hout =>
    chart_factor_mem_level_two F hBounds2 hout⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
