/- Reading edition
Proves monicity, degree bounds, and an evaluation identity for the transformed bivariate
polynomial under reciprocal substitution and rescaling of the second coordinate.
-/

import P.ExplicitBounds.M.MonicShiftedReciprocalTransform

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

section Ring
variable {R : Type*} [CommRing R]

private theorem nested_polynomial_eq_sum (G : MvPolynomial (Fin 2) R) :
    toIteratedPolynomial G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [toIteratedPolynomial, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem coeff_nested_polynomial_eq_sum (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (toIteratedPolynomial G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [nested_polynomial_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem exponent_sum_le_totalDegree {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem nested_polynomial_map {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    toIteratedPolynomial (G.map f) = (toIteratedPolynomial G).map (mapRingHom f) := by
  simp only [toIteratedPolynomial]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem nested_natDegree_le_totalDegree (G : MvPolynomial (Fin 2) R) : (toIteratedPolynomial G).natDegree ≤ G.totalDegree := by
  rw [nested_polynomial_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := exponent_sum_le_totalDegree hd; omega)

theorem nested_coeff_natDegree_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((toIteratedPolynomial G).coeff j).natDegree ≤ δ - j := by
  rw [coeff_nested_polynomial_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := exponent_sum_le_totalDegree hd; omega)
  · simp

private theorem nat_degree_shifted_reciprocal_le (δ : ℕ) (e : R) (p : R[X]) :
    (shiftedReciprocal δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hDegLinear : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have hDegPow : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hDegLinear)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le hDegPow))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem coeff_sum_C_mul_X_pow2 (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem degree_sum_C_mul_X_pow_lt (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sum_C_mul_X_pow2, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem shifted_monic_monic (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (monicShiftedReciprocal δ e G).Monic :=
  monic_X_pow_add (degree_sum_C_mul_X_pow_lt _ _)

theorem shifted_monic_natDegree (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (monicShiftedReciprocal δ e G).natDegree = (toIteratedPolynomial G).natDegree := by
  rw [monicShiftedReciprocal, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_C_mul_X_pow_lt _ _

theorem shifted_monic_coeff_natDegree_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((monicShiftedReciprocal δ e G).coeff i).natDegree ≤ δ * ((monicShiftedReciprocal δ e G).natDegree - i) := by
  rw [shifted_monic_natDegree, monicShiftedReciprocal, coeff_add, coeff_X_pow, coeff_sum_C_mul_X_pow2]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (nat_degree_shifted_reciprocal_le _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (nat_degree_shifted_reciprocal_le _ _ _)))).trans ?_
    have : (toIteratedPolynomial G).natDegree - i = ((toIteratedPolynomial G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem eval_shifted_reciprocal {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (shiftedReciprocal δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [shiftedReciprocal, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem eval_to_iterated_polynomial {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (toIteratedPolynomial G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (toIteratedPolynomial G) = _
  rw [toIteratedPolynomial, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem scaled_monic_sum_identity {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem eval_shifted_monic {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (toIteratedPolynomial G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (monicShiftedReciprocal δ e G).eval₂ (eval₂RingHom g t) ((toIteratedPolynomial G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (toIteratedPolynomial G).natDegree) * (toIteratedPolynomial G).leadingCoeff.eval₂ g x ^
          ((toIteratedPolynomial G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have hCoeffDeg : ∀ j, ((toIteratedPolynomial G).coeff j).natDegree ≤ δ :=
    fun j => (nested_coeff_natDegree_le hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (shiftedReciprocal δ e ((toIteratedPolynomial G).coeff j)).eval₂ g t =
      t ^ δ * ((toIteratedPolynomial G).coeff j).eval₂ g x :=
    fun j => eval_shifted_reciprocal g e (hCoeffDeg j) ht
  have hsN : (shiftedReciprocal δ e (toIteratedPolynomial G).leadingCoeff).eval₂ g t =
      t ^ δ * (toIteratedPolynomial G).leadingCoeff.eval₂ g x :=
    eval_shifted_reciprocal g e (hCoeffDeg _) ht
  rw [← eval_to_iterated_polynomial, eval₂_eq_sum_range (p := toIteratedPolynomial G), Finset.sum_range_succ, monicShiftedReciprocal]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact scaled_monic_sum_identity hN (t ^ δ) _ y (fun j => ((toIteratedPolynomial G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem value_shifted_monic {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (toIteratedPolynomial G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    evalBivariate φ t ((toIteratedPolynomial G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (monicShiftedReciprocal δ (e : 𝓞 K) G₀) =
      t ^ (δ * (toIteratedPolynomial G₀).natDegree) * (toIteratedPolynomial G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((toIteratedPolynomial G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact eval_shifted_monic _ G₀ hδ hN _ x y t hte

end ArithBounds.FunctionFieldReduction
