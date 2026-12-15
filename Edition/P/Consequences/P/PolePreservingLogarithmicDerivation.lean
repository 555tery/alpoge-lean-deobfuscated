/- Reading edition
Uses discrete valuation estimates and an algebraic residue hypothesis to construct a
derivation preserving poles and bounding logarithmic derivatives of nonzero integral
elements.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ExactFormCombinationVanishes
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem le_exp_neg_one_of_lt_one3 {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem exists_exp_neg_nat_of_le_one {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem exists_exp_pos_nat_of_one_lt {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem right_eq_one_of_mul_eq_one_of_le_one {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem valuation_base_eq_one (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem valuation_aeval_le_one2 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem log_derivative_mul (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem log_deriv_pow (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, log_derivative_mul δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem exists_pole_preserving_derivation [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (hScaledBound16 : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValPiLe : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have hValLtOne11 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, hDNonzero⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, hWitness31, hJ₀⟩, hIndexJ⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, hCoeff2, rfl⟩
      have h := hScaledBound16 x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr hCoeff2), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, hDNonzero, rfl⟩
  have hValPow3 : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with hScaledDeriv
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases hCoeff2 : D x = 0
    · rw [hCoeff2, map_zero, mul_zero]
      exact zero_le'
    rw [hValPow3, ← WithZero.exp_log ((map_ne_zero v).mpr hCoeff2), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := hIndexJ _ ⟨x, hx, hCoeff2, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, hValPow3, ← WithZero.exp_log ((map_ne_zero v).mpr hWitness31), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, hfNeZero2, hfd, hfv⟩ := Nat.find_spec hex
  have hMin2 : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have hdeg : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv hfNeZero2
    rw [Polynomial.aeval_C, valuation_base_eq_one v hE (fun h' => hfNeZero2 (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => hdeg (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have hValMul3 : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (valuation_aeval_le_one2 v hE hx₀ _) (hMin2 _ hf' (Polynomial.natDegree_derivative_lt hdeg))
  set z := Polynomial.aeval x₀ f / π with hzDef2
  have hz : Polynomial.aeval x₀ f = π * z := by rw [hzDef2, mul_div_cancel₀ _ hPiNeZero]
  have hValNe : v z ≤ 1 := by
    rw [hzDef2, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact le_exp_neg_one_of_lt_one3 hfv
  have hValOne9 : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, hValMul3, hP2, mul_one]
  have hUpper : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z hValNe)) hValLtOne11
  have hPowLe : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hValOne9
    by_contra hNonzero
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hValNe (hP1 π hValPiLe)) hNonzero
    have := (v.map_add _ _).trans_lt (max_lt hUpper hlt)
    rw [hValOne9] at this
    exact lt_irrefl _ this
  have hValPiOne : v (pa π) = 1 := by
    rw [map_mul] at hPowLe
    exact right_eq_one_of_mul_eq_one_of_le_one hValNe (hP1 π hValPiLe) hPowLe
  set δ : Derivation E K K := π • pa with hDelta2
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have hQLower : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have hOneLeExp : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have hExpLt2 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hLPull : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ hPiNeZero, hValPiOne]
  have hValPowN : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hEstimate20 : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (hQLower x hx).trans hOneLeExp, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := exists_exp_neg_nat_of_le_one ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with hwDef5
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ hPiNeZero)
    have hwv : v w = 1 := by
      rw [hwDef5, map_div₀, hn, hValPowN, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [hwDef5, mul_div_cancel₀ _ (pow_ne_zero _ hPiNeZero)]
    rw [hxw, log_derivative_mul δ (pow_ne_zero _ hPiNeZero) hw0, log_deriv_pow δ hPiNeZero]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hLPull, mul_one]
      exact hEstimate20 n
    · rw [map_div₀, hwv, div_one]
      exact (hQLower w (le_of_eq hwv)).trans hOneLeExp
  · obtain ⟨n, hnNonneg, hn⟩ := exists_exp_pos_nat_of_one_lt hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with hwDef5
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ hPiNeZero)
    have hwv : v w = 1 := by
      rw [hwDef5, map_mul, hn, hValPowN, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [hwDef5, log_derivative_mul δ hs0 (pow_ne_zero _ hPiNeZero), log_deriv_pow δ hPiNeZero]
      ring
    have hNormV : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, hLPull, mul_one, ← map_natCast (algebraMap E K)]
      exact valuation_base_eq_one v hE (Nat.cast_ne_zero.mpr hnNonneg.ne')
    have hValuation2 : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (hQLower w (le_of_eq hwv)) hExpLt2
    have hLAux2 : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (hNormV ▸ hValuation2), hNormV]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hLAux2, one_mul]
    exact hs

end ArithmeticResults.LogCotangent2.ExactFormCombinationVanishes
