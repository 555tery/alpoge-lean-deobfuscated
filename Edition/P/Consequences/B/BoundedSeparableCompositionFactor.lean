/- Reading edition
Constructs a bounded separable quotient of a scaled polynomial composition by the inner
derivative when the outer polynomial is separable and vanishes on all critical values.
-/

module
public import P.Consequences.I.IntegerPolynomialFactorCoefficients
public import P.Consequences.I.IntegralPolynomialHeightArithmetic
public import P.Consequences.C.CriticalValuePolynomialFactorization

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma exists_int_polynomial_degree_coeff_bound {P : ℚ[X]} {e H : ℕ} (h : IntegralPolynomialSize P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, hzEq2⟩ := h.2 i
    have hq5 : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast hq5.trans hzEq2.symm
    rw [this]
    exact hz

def compositionFactorBound (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem composition_factor_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    compositionFactorBound e H ≤ compositionFactorBound e' H' := by
  unfold compositionFactorBound
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem composition_factor_bound_primrec : Primrec₂ compositionFactorBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have hAdd2 := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have hPrimrecSuccMul : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (hAdd2.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp hPrimrecSuccMul (hPowPrimrec.comp (hAdd2.comp hPrimrecSuccMul (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (hPowPrimrec.comp (Primrec.const 2) hee) (hAdd2.comp hee (Primrec.const 1))
  exact hAdd2.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem exists_bounded_separable_factor {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (hRoot6 : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : IntegralPolynomialSize p e H)
    (hgs : IntegralPolynomialSize g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      IntegralPolynomialSize (Polynomial.C (κ : ℚ) * g) e (compositionFactorBound e H) ∧
      IntegralPolynomialSize G (e * e) (compositionFactorBound e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := critical_value_factorization p g hp1 hg hRoot6
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := exists_int_polynomial_degree_coeff_bound (hgs.comp hps)
  obtain ⟨d, hd, -, hHLe⟩ := exists_int_polynomial_degree_coeff_bound hps.derivative2
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have hKappaCont : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hKappaPos : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr hDNeZero)
  have hKappaCast : (κ : ℚ) ≠ 0 := by exact_mod_cast hKappaPos.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← hKappaCont]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have hGEq8 : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have hGFactor : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [hGEq8, hG₀]
    ring
  have hCeilBound2 : κ ≤ e * H := by
    have hNonzero : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hDNeZero
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) hNonzero
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hHLe _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, hKappaPos, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, hGEq8]
  · rw [hGFactor]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit hKappaCast)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [hGFactor]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [hGFactor]
    exact dvd_mul_left _ _
  · have hC := hgs.mul_int_constant (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold compositionFactorBound
    exact (Nat.mul_le_mul_right H hCeilBound2).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) hfNe).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (abs_factor_coeff_le hfNe (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold compositionFactorBound
    exact_mod_cast Nat.le_add_left _ _

end ArithmeticResults
