/- Reading edition
Establishes linearity over derivation constants and uses a telescoping sum to show that
the truncated differential operator sends multiples of the base element into its pth power
ideal.
-/

import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section

namespace ArithBounds.Curves2

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (deriv4 : Derivation K B B)

private theorem derivation_mul (a b : B) : deriv4 (a * b) = a * deriv4 b + b * deriv4 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem scaled_derivative_succ_succ (g u : B) (j : ℕ) :
    scaledDerivativeIterate deriv4 g u (j + 2) = g * deriv4 (scaledDerivativeIterate deriv4 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (deriv4 g * scaledDerivativeIterate deriv4 g u (j + 1)) := rfl

private theorem scaled_derivative_const_mul {c : B} (hc : deriv4 c = 0) (g u : B) :
    ∀ j, scaledDerivativeIterate deriv4 g (c * u) j = c * scaledDerivativeIterate deriv4 g u j
  | 0 => rfl
  | 1 => by simp [scaledDerivativeIterate, hc]
  | j + 2 => by
    rw [scaled_derivative_succ_succ, scaled_derivative_succ_succ, scaled_derivative_const_mul hc g u (j + 1),
      derivation_mul, hc]
    ring

private theorem scaled_derivative_add (g u v : B) :
    ∀ j, scaledDerivativeIterate deriv4 g (u + v) j = scaledDerivativeIterate deriv4 g u j + scaledDerivativeIterate deriv4 g v j
  | 0 => rfl
  | 1 => map_add deriv4 u v
  | j + 2 => by
    rw [scaled_derivative_succ_succ, scaled_derivative_succ_succ, scaled_derivative_succ_succ,
      scaled_derivative_add g u v (j + 1), map_add]
    ring

theorem truncated_taylor_const_mul (p : ℕ) (g w0 : B) {c : B} (hc : deriv4 c = 0) (u : B) :
    scaledTaylorSum p deriv4 g w0 (c * u) = c * scaledTaylorSum p deriv4 g w0 u := by
  simp only [scaledTaylorSum, scaled_derivative_const_mul deriv4 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem truncated_taylor_add (p : ℕ) (g w0 u v : B) :
    scaledTaylorSum p deriv4 g w0 (u + v) = scaledTaylorSum p deriv4 g w0 u + scaledTaylorSum p deriv4 g w0 v := by
  simp only [scaledTaylorSum, scaled_derivative_add, mul_add, Finset.sum_add_distrib]
  ring

theorem truncated_taylor_sub_mem_span (p : ℕ) (g w0 u : B) :
    scaledTaylorSum p deriv4 g w0 u - g ^ (2 * p) * u ∈ Ideal.span {w0} := by
  rw [scaledTaylorSum, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem derivation_mem_span_pow_pred {w0 x : B} (n : ℕ) (hx : x ∈ Ideal.span {w0 ^ n}) :
    deriv4 x ∈ Ideal.span {w0 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_mul, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * deriv4 w0, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (Nat.sub_le n 1))

private theorem scaled_derivative_base_mul_one (g w0 E : B) (hw0 : deriv4 w0 = g) :
    scaledDerivativeIterate deriv4 g (w0 * E) 1 = w0 * scaledDerivativeIterate deriv4 g E 1 + g * E := by
  simp only [scaledDerivativeIterate, derivation_mul, hw0]
  ring

private theorem scaled_derivative_base_mul_succ_succ (g w0 E : B) (hw0 : deriv4 w0 = g) :
    ∀ j, scaledDerivativeIterate deriv4 g (w0 * E) (j + 2) =
      w0 * scaledDerivativeIterate deriv4 g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * scaledDerivativeIterate deriv4 g E (j + 1)
  | 0 => by
    rw [scaled_derivative_succ_succ, scaled_derivative_succ_succ, scaled_derivative_base_mul_one deriv4 g w0 E hw0]
    simp only [scaledDerivativeIterate, map_add, derivation_mul, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := scaled_derivative_succ_succ deriv4 g E j
    rw [scaled_derivative_succ_succ, scaled_derivative_succ_succ deriv4 g E (j + 1),
      scaled_derivative_base_mul_succ_succ g w0 E hw0 j]
    simp only [map_add, derivation_mul, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem scaled_derivative_commutator_mem (p : ℕ) (g w0 secondGenerator E : B)
    (hw1 : deriv4 secondGenerator = -(w0 ^ (p - 1) * g)) :
    ∀ j, scaledDerivativeIterate deriv4 g (secondGenerator * E) j - secondGenerator * scaledDerivativeIterate deriv4 g E j ∈
      Ideal.span {w0 ^ (p - j)}
  | 0 => by simp [scaledDerivativeIterate]
  | 1 => by
    rw [scaledDerivativeIterate, scaledDerivativeIterate, derivation_mul, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := scaled_derivative_commutator_mem p g w0 secondGenerator E hw1 (j + 1)
    have hD := derivation_mem_span_pow_pred deriv4 _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {w0 ^ (p - (j + 1))} ≤ Ideal.span {w0 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w0 (by omega))
    have hw : deriv4 secondGenerator ∈ Ideal.span {w0 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (by omega))))
    have heq : scaledDerivativeIterate deriv4 g (secondGenerator * E) (j + 2) - secondGenerator *
        scaledDerivativeIterate deriv4 g E (j + 2) =
        g * deriv4 (scaledDerivativeIterate deriv4 g (secondGenerator * E) (j + 1) - secondGenerator *
            scaledDerivativeIterate deriv4 g E (j + 1)) +
          g * scaledDerivativeIterate deriv4 g E (j + 1) * deriv4 secondGenerator - ((2 * j + 1 : ℕ) : B) * deriv4 g *
          (scaledDerivativeIterate deriv4 g (secondGenerator * E) (j + 1) - secondGenerator *
              scaledDerivativeIterate deriv4 g E (j + 1)) := by
      rw [scaled_derivative_succ_succ, scaled_derivative_succ_succ, map_sub, derivation_mul deriv4 secondGenerator]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem truncated_taylor_base_mul_partial_sum (p : ℕ) [CharP K p] (g w0 E : B) (hw0 : deriv4 w0 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (w0 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-w0) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          scaledDerivativeIterate deriv4 g (w0 * E) j =
      (-w0) ^ (n + 1) * w0 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * scaledDerivativeIterate deriv4 g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      scaled_derivative_base_mul_one deriv4 g w0 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      truncated_taylor_base_mul_partial_sum p g w0 E hw0 n (by omega), scaled_derivative_base_mul_succ_succ deriv4 g w0 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem truncated_taylor_base_mul_mem_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w0 E : B)
    (hw0 : deriv4 w0 = g) :
    scaledTaylorSum p deriv4 g w0 (w0 * E) ∈ Ideal.span {w0 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [scaledTaylorSum, truncated_taylor_base_mul_partial_sum deriv4 (q + 2) g w0 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * scaledDerivativeIterate deriv4 g E (q + 1), by ring⟩

theorem truncated_taylor_aux_mul_mem_span (p : ℕ) (g w0 secondGenerator E : B) (hw1 : deriv4 secondGenerator = -(w0 ^ (p - 1) * g)) :
    scaledTaylorSum p deriv4 g w0 (secondGenerator * E) ∈ Ideal.span {w0 ^ p, secondGenerator} := by
  have h1 : secondGenerator ∈ Ideal.span ({w0 ^ p, secondGenerator} : Set B) := Ideal.subset_span (by simp)
  have h0 : w0 ^ p ∈ Ideal.span ({w0 ^ p, secondGenerator} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (scaled_derivative_commutator_mem deriv4 p g w0 secondGenerator E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have hIndicatorPowSplit : w0 ^ p = w0 ^ j * w0 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [hIndicatorPowSplit, neg_pow]
  ring

end ArithBounds.Curves2
