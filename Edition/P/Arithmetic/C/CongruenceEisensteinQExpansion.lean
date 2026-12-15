/- Reading edition
Derives the q-expansion of the level p Eisenstein series restricted to a residue class. It
expands each congruence row by a Lipschitz formula and regroups the double sum over
divisor pairs into explicit coefficients.
-/

module
public import P.Arithmetic.L.LevelPEisensteinQExpansion

public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane

private noncomputable def lipschitzTerm (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) : ℂ :=
  (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
    ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r)

private noncomputable def congruenceRowSum (p k : ℕ) (b : ZMod p) (τ : ℍ) (d : ℕ) : ℂ :=
  ∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0

private noncomputable def doubleSeriesTerm (p k : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (τ : ℍ) (x : ℕ × ℕ) : ℂ :=
  if x.1 = 0 then 0 else ((2 * π * Complex.I) ^ k)⁻¹ *
    ((if (x.1 : ZMod p) = a 0 then lipschitzTerm p k (a 1) τ x.1 x.2 else 0) +
      (-1) ^ k * if (x.1 : ZMod p) = -a 0 then lipschitzTerm p k (-a 1) τ x.1 x.2 else 0)

private lemma neg_two_pi_I_pow (k : ℕ) :
    (-2 * π * Complex.I : ℂ) ^ k = (-1) ^ k * (2 * π * Complex.I) ^ k := by
  rw [show (-2 * π * Complex.I : ℂ) = -(2 * π * Complex.I) by ring, neg_pow]

private lemma two_pi_I_pow_ne_zero (k : ℕ) : (2 * π * Complex.I : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

private lemma norm_lipschitzTerm (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) :
    ‖lipschitzTerm p k b τ d r‖ = ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ (d * r)) := by
  simp only [lipschitzTerm, norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, Complex.norm_natCast]
  ring

private lemma norm_lipschitzTerm_le (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (b : ZMod p) (τ : ℍ) {d : ℕ}
    (hd : d ≠ 0) (r : ℕ) :
    ‖lipschitzTerm p k b τ d r‖ ≤ ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      (‖Function.Periodic.qParam p τ‖ ^ (d - 1) *
        ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ r)) := by
  rw [norm_lipschitzTerm]
  gcongr ?_ * ?_
  set t := ‖Function.Periodic.qParam p τ‖
  have hPos12 : 0 ≤ t := norm_nonneg _
  have htLower : t ≤ 1 := (UpperHalfPlane.norm_qParam_lt_one p τ).le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have h : d - 1 + r ≤ d * r := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc (r : ℝ) ^ (k - 1) * t ^ (d * r) ≤ (r : ℝ) ^ (k - 1) * t ^ (d - 1 + r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hPos12 htLower h) (by positivity)
      _ = t ^ (d - 1) * ((r : ℝ) ^ (k - 1) * t ^ r) := by rw [pow_add]; ring

private lemma summable_doubleSeriesTerm (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ) :
    Summable (doubleSeriesTerm p k a τ) := by
  set t := ‖Function.Periodic.qParam p τ‖
  set K := ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖
  have ht : t < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have hPos12 : 0 ≤ t := norm_nonneg _
  have hg : Summable fun d : ℕ => t ^ (d - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hPos12 ht
  have hf : Summable fun r : ℕ => (r : ℝ) ^ (k - 1) * t ^ r :=
    summable_pow_mul_geometric_of_norm_lt_one (k - 1) (by rwa [Real.norm_of_nonneg hPos12])
  have hgf := (hg.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)).mul_left
    (‖((2 * π * Complex.I) ^ k)⁻¹‖ * (K + K))
  refine hgf.of_norm_bounded fun x => ?_
  obtain ⟨d, r⟩ := x
  by_cases hd : d = 0
  · simp only [doubleSeriesTerm, hd, ↓reduceIte, norm_zero]; positivity
  · simp only [doubleSeriesTerm, hd, ↓reduceIte]
    rw [norm_mul, mul_assoc _ (K + K)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    gcongr
    · split_ifs
      · exact norm_lipschitzTerm_le p k hk _ τ hd r
      · simp only [norm_zero]; positivity
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      split_ifs
      · exact norm_lipschitzTerm_le p k hk _ τ hd r
      · simp only [norm_zero]; positivity

private lemma hasSum_divisorsAntidiagonal_of_zero {F : ℕ × ℕ → ℂ} {T : ℂ} (hF : HasSum F T)
    (h0 : ∀ x : ℕ × ℕ, x.1 * x.2 = 0 → F x = 0) :
    HasSum (fun m : ℕ => ∑ x ∈ m.divisorsAntidiagonal, F x) T := by
  let e : (Σ m : ℕ, m.divisorsAntidiagonal) → ℕ × ℕ := fun y => y.2.1
  have he : Function.Injective e := by
    rintro ⟨m, x, hx⟩ ⟨n, y, hy⟩ h
    simp only [e] at h
    subst h
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    obtain rfl : m = n := hx.1.symm.trans hy.1
    rfl
  have hFEq : HasSum (F ∘ e) T := (he.hasSum_iff fun x hx => h0 x (by
    by_contra hNonzero
    exact hx ⟨⟨x.1 * x.2, x, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, hNonzero⟩⟩, rfl⟩)).2 hF
  exact hFEq.sigma fun m => Finset.hasSum _ F

private lemma doubleSeriesTerm_eq_zero_of_mul_eq_zero (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ)
    (x : ℕ × ℕ) (hx : x.1 * x.2 = 0) : doubleSeriesTerm p k a τ x = 0 := by
  rcases mul_eq_zero.1 hx with h | h
  · simp [doubleSeriesTerm, h]
  · have h0 : ∀ b d, lipschitzTerm p k b τ d x.2 = 0 := fun b d => by
      simp [lipschitzTerm, h, zero_pow (by omega : k - 1 ≠ 0)]
    simp [doubleSeriesTerm, h0]

private lemma hasSum_doubleSeriesTerm_row (hL : CongruenceRowLipschitz) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) {d : ℕ} (hd : d ≠ 0) :
    HasSum (fun r => doubleSeriesTerm p k a τ (d, r)) (((2 * π * Complex.I) ^ k)⁻¹ *
      ((if (d : ZMod p) = a 0 then congruenceRowSum p k (a 1) τ d else 0) +
        (-1) ^ k * if (d : ZMod p) = -a 0 then congruenceRowSum p k (-a 1) τ d else 0)) := by
  simp only [doubleSeriesTerm, hd, ↓reduceIte]
  refine (HasSum.add ?_ (HasSum.mul_left _ ?_)).mul_left _
  · split_ifs
    · exact hL p k d (a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero
  · split_ifs
    · exact hL p k d (-a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero

private lemma sum_divisorsAntidiagonal_eq_coeff (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) {m : ℕ}
    (hm : m ≠ 0) : ∑ x ∈ m.divisorsAntidiagonal, doubleSeriesTerm p k a τ x =
      eisensteinQCoeff p k a m * Function.Periodic.qParam p τ ^ m := by
  have hs := Nat.sum_divisorsAntidiagonal (n := m) (fun d r => doubleSeriesTerm p k a τ (d, r))
  simp only [Prod.mk.eta] at hs
  rw [hs, eisensteinQCoeff]
  simp only [hm, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdNonneg : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h2 := two_pi_I_pow_ne_zero k
  simp only [doubleSeriesTerm, hdNonneg, ↓reduceIte, lipschitzTerm, hdm]
  rw [neg_two_pi_I_pow, neg_mul (a 1)]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> simp only [h] <;> split_ifs <;> field_simp <;> ring

private noncomputable def signedRowSum (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j : ℤ) : ℂ :=
  if (j : ZMod p) = a 0 then
    ∑' n : ℤ, (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0

private lemma eisSummand_indicator_eq (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j n : ℤ) :
    (if (fun i => ((![j, n] i : ℤ) : ZMod p)) = a then
        EisensteinSeries.eisSummand k ![j, n] τ else 0) =
      if (j : ZMod p) = a 0 then
        (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 := by
  have hc : ((fun i => ((![j, n] i : ℤ) : ZMod p)) = a) ↔
      ((j : ZMod p) = a 0 ∧ (n : ZMod p) = a 1) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [hc, ite_and, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  simp

private lemma hasSum_signedRowSum_eisenstein (p k : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (a : Fin 2 → ZMod p)
    (τ : ℍ) : HasSum (signedRowSum p k a τ) (∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) := by
  set f : (Fin 2 → ℤ) → ℂ := fun v =>
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  have hf : Summable f := by
    refine (EisensteinSeries.summable_norm_eisSummand (k := k) (by exact_mod_cast hk) τ).of_norm_bounded
      fun v => ?_
    simp only [f]
    split_ifs <;> simp
  have he : HasSum (f ∘ (finTwoArrowEquiv ℤ).symm) (∑' v, f v) :=
    ((finTwoArrowEquiv ℤ).symm.hasSum_iff).2 hf.hasSum
  refine he.prod_fiberwise fun j => ?_
  have hs := ((finTwoArrowEquiv ℤ).symm.summable_iff.2 hf).prod_factor j
  have hPointwise : ∀ n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) = if (j : ZMod p) = a 0 then
      (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 :=
    fun n => eisSummand_indicator_eq p k a τ j n
  have hAction4 : signedRowSum p k a τ j = ∑' n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) := by
    simp only [hPointwise, signedRowSum]
    split_ifs <;> simp
  rw [hAction4]
  exact hs.hasSum

private lemma signedRowSum_natCast (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    signedRowSum p k a τ d = if (d : ZMod p) = a 0 then congruenceRowSum p k (a 1) τ d else 0 := by
  simp [signedRowSum, congruenceRowSum]

private lemma signedRowSum_neg_natCast (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    signedRowSum p k a τ (-d) =
      (-1) ^ k * if (d : ZMod p) = -a 0 then congruenceRowSum p k (-a 1) τ d else 0 := by
  have hsum : ∑' n : ℤ, (if (n : ZMod p) = a 1 then ((((-d : ℤ) : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      (-1) ^ k * congruenceRowSum p k (-a 1) τ d := by
    rw [congruenceRowSum, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      if (n : ZMod p) = -a 1 then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_natCast, neg_inj]
    split_ifs
    · rw [show -(d : ℂ) * τ + n = -((d : ℂ) * τ + -n) by ring, neg_pow, mul_inv, ← inv_pow,
        inv_neg_one]
    · rw [mul_zero]
  rw [signedRowSum, hsum]
  simp only [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg]
  split_ifs <;> simp

private lemma coeff_zero_eq_signedRowSum_zero (hC : HurwitzBernoulliValue) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    eisensteinQCoeff p k a 0 = ((2 * π * Complex.I) ^ k)⁻¹ * signedRowSum p k a τ 0 := by
  simp only [eisensteinQCoeff, signedRowSum, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
  by_cases h : a 0 = 0
  · simp only [h, ↓reduceIte, hC p k (a 1) hk]
    rw [inv_mul_cancel_left₀ (two_pi_I_pow_ne_zero k)]
  · simp [h, Ne.symm h]

theorem congruence_eisenstein_qExpansion : EisensteinQExpansionAssembly := by
  intro hC hL p k _ a τ hk
  have hkBound6 : 2 ≤ k := by omega
  set c : ℂ := ((2 * π * Complex.I) ^ k)⁻¹
  set S := ∑' v : Fin 2 → ℤ,
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  set R := signedRowSum p k a τ
  have hRS : HasSum R S := hasSum_signedRowSum_eisenstein p k hk a τ
  obtain ⟨T, hT⟩ := summable_doubleSeriesTerm p k hkBound6 a τ
  have hAction4 : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d))) T := by
    refine hT.prod_fiberwise fun d => ?_
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte]
      simp [doubleSeriesTerm]
    · simp only [hd, ↓reduceIte, R, signedRowSum_natCast, signedRowSum_neg_natCast]
      exact hasSum_doubleSeriesTerm_row hL p k hkBound6 a τ hd
  have hOffDiag2 : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d)))
      (c * (S + R 0) - 2 * c * R 0) := by
    convert (hRS.nat_add_neg.mul_left c).sub (hasSum_ite_eq (0 : ℕ) (2 * c * R 0)) using 1
    funext d
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte, Nat.cast_zero, neg_zero]
      ring
    · simp [hd]
  have hTAux2 := hAction4.unique hOffDiag2
  have hm := hasSum_divisorsAntidiagonal_of_zero hT (doubleSeriesTerm_eq_zero_of_mul_eq_zero p k hkBound6 a τ)
  convert hm.add (hasSum_ite_eq (0 : ℕ) (c * R 0)) using 1
  · funext m
    by_cases hm0 : m = 0
    · simp [hm0, coeff_zero_eq_signedRowSum_zero hC p k hkBound6 a τ, R, c]
    · simp [hm0, sum_divisorsAntidiagonal_eq_coeff p k a τ hm0]
  · rw [hTAux2]
    ring

end ArithmeticCore.ExtendedVars.RationalPlaces
