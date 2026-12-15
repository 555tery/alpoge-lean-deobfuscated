/- Reading edition
Establishes coefficient degree and house bounds for derivative combinations, proves
compatibility with coefficient maps, and gives a Witt vector nonvanishing criterion using
algebraic norms.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.V.VectorFieldDerivativeHeights
import P.Arithmetic.P.PolynomialMatrixEntryHouseBounds
import P.Arithmetic.B.BivariatePolynomialMatrixRankCriteria
import P.Arithmetic.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.goodReductionFromPolynomialBounds
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.HeightElimination (logHouse)

section Ring
variable {R : Type} [CommRing R]

def directionalDerivative9 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.innerDerivative2 G

theorem map_norm_from_zero {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (norm2 G H).map f = norm2 (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.map_adjoin_root_norm_mk (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem rectangle_representation_map {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : RectangleRepresentation a N G) : RectangleRepresentation a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem bivariate_map_map {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem map_directional_derivative2 {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (directionalDerivative9 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.innerDerivative2 (G.map (mapRingHom f)) := by
  rw [directionalDerivative9, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.map_inner_derivative]

theorem nat_degree_coeff_derivative_le4 {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem inner_derivative_coeff_degree_le {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) (i : ℕ) :
    ((D.innerDerivative2 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.coeff_inner_derivative4]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem directional_deriv_coeff_degree_le {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) (l i : ℕ) :
    ((directionalDerivative9 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [directionalDerivative9, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (inner_derivative_coeff_degree_le hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (nat_degree_coeff_derivative_le4 hG i)

theorem directional_deriv_nat_degree_le {a N : ℕ} {G : R[X][X]} (hG : RectangleRepresentation a N G) (l : ℕ) :
    (directionalDerivative9 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.bidegreeAtMost.innerDerivative2 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem map_homogenized_eval_sum {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have hw2 : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem map_mv_polynomial_eval {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section TranscendenceBasisAlgSize
variable {F : Type} [Field F] [NumberField F]

theorem house_le_exp_of_log_house_le {v : 𝓞 F} {b : ℝ} (h : logHouse v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (logHouse v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_house_le_of_house_le_exp7 {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : logHouse v ≤ b := by
  unfold HeightElimination.logHouse
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem log_house_mul_le12 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := D.log_house_integral_mul_le x y

theorem log_house_one10 : logHouse (1 : 𝓞 F) = 0 := by
  unfold HeightElimination.logHouse
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem log_house_pow_le11 (x : 𝓞 F) (k : ℕ) : logHouse (x ^ k) ≤ k * logHouse x := by
  induction k with
  | zero => rw [pow_zero, log_house_one10]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [log_house_mul_le12 (x ^ k) x]

theorem coeff_house_bound_of_log_bound {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : Control G Λ) : D.coeffHouseBound G (Real.exp Λ) :=
  fun e => house_le_exp_of_log_house_le (h e.1 e.2)

theorem log_bound_of_coeff_house_bound {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.coeffHouseBound G (Real.exp Λ)) : Control G Λ :=
  fun i j => log_house_le_of_house_le_exp7 hΛ (h (i, j))

theorem coeff_house_bound_nat_cast_mul {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.coeffHouseBound P B) :
    D.coeffHouseBound ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.bivariateCoeff2 ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.bivariateCoeff2 P (i, j) := by
    unfold D.bivariateCoeff2
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.bivariateCoeff2 P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.bivariateCoeff2 P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem derivative_log_house_bounds {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : RectangleRepresentation a N G) (hB : Control G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    Control (directionalDerivative9 l G) (2 * Λ + base_proof a N 1) ∧ Control (derivative G) (2 * Λ + base_proof a N 1) ∧
      Control G (2 * Λ + base_proof a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : base_proof a N 1 = 30 * a * N ^ 2 := by simp [base_proof]
  have hNAux : (N : ℝ) ≤ base_proof a N 1 := by rw [hb]; nlinarith
  have hANLeBase : ((a * N : ℕ) : ℝ) ≤ base_proof a N 1 := by push_cast; rw [hb]; nlinarith
  have hNonneg6 : 0 ≤ base_proof a N 1 := by rw [hb]; positivity
  have hbe : base_proof a N 1 ≤ Real.exp (base_proof a N 1) := by linarith [Real.add_one_le_exp (base_proof a N 1)]
  have hEBound : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hlAux2 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have hExp : Real.exp (2 * Λ + base_proof a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (base_proof a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have hLambdaBound : 0 ≤ 2 * Λ + base_proof a N 1 := by linarith
  have hC := coeff_house_bound_of_log_bound hB
  have hProduct3 : D.bidegreeAtMost N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have hDerivationAux := D.coeffHouseBound.derivative2 hProduct3 hC
  have hCardLe := D.coeffHouseBound.innerDerivative2 hProduct3 hC
  have hH := (coeff_house_bound_nat_cast_mul l hDerivationAux).sub2 hCardLe
  have hEstimateAux : 1 ≤ Real.exp (base_proof a N 1) := Real.one_le_exp hNonneg6
  have hENonneg : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨log_bound_of_coeff_house_bound hLambdaBound (hH.mono ?_), log_bound_of_coeff_house_bound hLambdaBound
      (hDerivationAux.mono ?_), log_bound_of_coeff_house_bound hLambdaBound (hC.mono ?_)⟩
  · rw [hExp]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * base_proof a N 1 * Real.exp Λ := by
      have hLowerBound : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left hNAux hLowerBound]
    have h2 : ((l : ℝ) + 1) * base_proof a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (base_proof a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [hExp]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (base_proof a N 1) := by nlinarith
    nlinarith
  · rw [hExp]
    nlinarith

end TranscendenceBasisAlgSize

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem constant_coeff_ne_zero_of_norm {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.wittConstCoeff (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, hvNorm⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : PrimeFieldClosure p) = 0 := by
    have := congrArg (D.wittConstCoeff.comp σ) hvNorm
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem good_reduction_combined_bound {c e Λ L hFrame10 : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hAAux6 : hFrame10 = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + hFrame10) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (hFrame10 + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have heAux2 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have hOneTwenty : 120 ≤ 30 * c * e := by nlinarith
  have hConstNonneg5 : 0 ≤ hFrame10 := by rw [hAAux6]; exact mul_nonneg (by positivity) (by linarith)
  have hAtomTight : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have hT1 : 1 ≤ T := by linarith
  have hNonneg6 : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have hBounds2 : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have hConstLe8 : hFrame10 ≤ 3 * b ^ 5 * T := by
    rw [hAAux6]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 hBounds2 (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have hMulLe3 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have hBLePow : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have hpLarge : 0 < b ^ 8 := pow_pos hNonneg6 8
  have hSixBound5 : 0 < b ^ 6 := pow_pos hNonneg6 6
  have hPowFiveLeEight : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 hpLarge.le
  have hScaledG : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this hSixBound5.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + hFrame10) ≤ b ^ 10 * T := by
    have h1 : 1 + hFrame10 ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul heAux2 this (by positivity) hNonneg6.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + hFrame10) = 50 * (e * (c + 1) ^ 2) * (1 + hFrame10) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right hPowFiveLeEight (by linarith)
  have hEstimate13 : e * Λ ≤ b ^ 10 * T := by nlinarith
  have zilber_pink_of_orthogonal_to_both : e * (hFrame10 + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : hFrame10 + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (hFrame10 + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul heAux2 h1 (by linarith) hNonneg6.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right hScaledG (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (hFrame10 + c * L + (c + 1)) = e * (hFrame10 + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end ArithmeticCore.EffectiveDiophantineBounds.goodReductionFromPolynomialBounds
