/- Reading edition
Uses a quadratic Taylor expansion and a Bézout identity to strengthen the valuation bound
on α − m when p² divides the polynomial value at m.
-/

module
public import P.Consequences.M.MultivariateSquareSieveReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial NumberField IsDedekindDomain

private lemma le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (h : a < 1) :
    a ≤ WithZero.exp (-1) := by
  have h1 : WithZero.exp (-1 : ℤ) * WithZero.exp 1 = 1 := by
    rw [← WithZero.exp_add]; simp
  exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 (h1 ▸ h)

private lemma valuation_int_eq_one_of_not_dvd {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K)) (hAux3 : (p : 𝓞 K) ∈ w.asIdeal) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : w.valuation K (n : K) = 1 := by
  have hcop : IsCoprime (p : ℤ) n := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 hn
  obtain ⟨a, b, hab⟩ := hcop
  have hmem : (n : 𝓞 K) ∉ w.asIdeal := by
    intro hNormEq
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * p + b * n : ℤ) : 𝓞 K) = 1 := by rw [hab]; simp
    rw [← h1]
    push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hAux3) (w.asIdeal.mul_mem_left _ hNormEq)
  have hcast : (n : K) = algebraMap (𝓞 K) K (n : 𝓞 K) := by simp
  rw [hcast]
  refine le_antisymm (w.valuation_le_one _) ?_
  exact not_lt.1 fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)

private lemma valuation_int_cast_le_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  have hcast : (n : K) = algebraMap (𝓞 K) K (n : 𝓞 K) := by simp
  rw [hcast]
  exact w.valuation_le_one _

private lemma exists_integral_quadratic_remainder2 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (f : ℤ[X]) (m : ℤ) (x : K) (hx : w.valuation K x ≤ 1) :
    ∃ k : K, w.valuation K k ≤ 1 ∧
      aeval ((m : K) + x) f =
        ((f.eval m : ℤ) : K) + ((f.derivative.eval m : ℤ) : K) * x + k * x ^ 2 := by
  set S := (w.valuation K).integer
  let xs : S := ⟨x, hx⟩
  obtain ⟨k, hk⟩ := binomExpansion (f.map (Int.castRingHom S)) (m : S) xs
  refine ⟨(k : K), k.2, ?_⟩
  have hS : ∀ (g : ℤ[X]) (y : S), ((g.eval₂ (Int.castRingHom S) y : S) : K) =
      g.eval₂ (Int.castRingHom K) (y : K) := by
    intro g y
    exact (Polynomial.hom_eval₂ g (Int.castRingHom S) S.subtype y).trans
      (by congr 1)
  rw [derivative_map, eval_map, eval_map, eval_map] at hk
  have key := congrArg (fun y : S => (y : K)) hk
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, hS, Subring.coe_intCast] at key
  rw [aeval_def, algebraMap_int_eq, key, eval₂_at_intCast, eval₂_at_intCast]
  simp [xs]

theorem root_sub_int_valuation_le_exp_neg_two : RootValuationBoundOfPrimeSquareDvd := by
  intro K _ _ α f u v D m p hp hf hBezout hpAux hp2 w hAux3 hlt
  set x := α - (m : K) with hxDef
  obtain ⟨c, hc⟩ := hp2
  have hDerivative : ¬ (p : ℤ) ∣ f.derivative.eval m := by
    intro hd
    apply hpAux
    have hb := congrArg (Polynomial.eval m) hBezout
    simp only [eval_add, eval_mul, eval_C] at hb
    have hfm : (p : ℤ) ∣ f.eval m := ⟨p * c, by rw [hc]; ring⟩
    exact Dvd.dvd.mul_right (hb ▸ dvd_add (Dvd.dvd.mul_left hfm _) (Dvd.dvd.mul_left hd _)) _
  have hunit := valuation_int_eq_one_of_not_dvd hp w hAux3 hDerivative
  have hpLe : w.valuation K (p : K) ≤ WithZero.exp (-1) := by
    apply le_exp_neg_one_of_lt_one
    have hcast : (p : K) = algebraMap (𝓞 K) K (p : 𝓞 K) := by simp
    rw [hcast]
    exact (w.valuation_lt_one_iff_mem _).2 hAux3
  have hx1 : w.valuation K x ≤ WithZero.exp (-1) := le_exp_neg_one_of_lt_one hlt
  have hExpAux4 : WithZero.exp (-1 : ℤ) * WithZero.exp (-1) = WithZero.exp (-2) := by
    rw [← WithZero.exp_add]; norm_num
  obtain ⟨k, hk, hExp⟩ := exists_integral_quadratic_remainder2 w f m x hlt.le
  have hα : (m : K) + x = α := by rw [hxDef]; ring
  rw [hα, hf] at hExp
  have hfm : w.valuation K ((f.eval m : ℤ) : K) ≤ WithZero.exp (-2) := by
    rw [hc]; push_cast
    rw [map_mul, map_pow, ← hExpAux4, sq]
    calc w.valuation K (p : K) * w.valuation K (p : K) * w.valuation K (c : K)
        ≤ WithZero.exp (-1) * WithZero.exp (-1) * 1 := by
          gcongr
          exact valuation_int_cast_le_one w c
      _ = _ := mul_one _
  have hkx : w.valuation K (k * x ^ 2) ≤ WithZero.exp (-2) := by
    rw [map_mul, map_pow, ← hExpAux4, sq]
    calc w.valuation K k * (w.valuation K x * w.valuation K x)
        ≤ 1 * (WithZero.exp (-1) * WithZero.exp (-1)) := by gcongr
      _ = _ := one_mul _
  have hLin2 : ((f.derivative.eval m : ℤ) : K) * x = -(((f.eval m : ℤ) : K) + k * x ^ 2) := by
    linear_combination -hExp
  have hVal2 : w.valuation K x = w.valuation K (((f.derivative.eval m : ℤ) : K) * x) := by
    rw [map_mul, hunit, one_mul]
  rw [hVal2, hLin2, Valuation.map_neg]
  exact (Valuation.map_add _ _ _).trans (max_le hfm hkx)

end ArithmeticResults.PolynomialSieveBounds
