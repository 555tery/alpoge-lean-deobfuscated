/- Reading edition
Constructs a nonzero rational polynomial of controlled height vanishing exactly at
critical values of p, using a resultant with the derivative and an explicit primitive
recursive height bound.
-/

module
public import P.Consequences.I.IntegralPolynomialHeightArithmetic

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def criticalValueHeightBound (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

theorem criticalValueHeightBound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    criticalValueHeightBound e H ≤ criticalValueHeightBound e' H' := by
  unfold criticalValueHeightBound
  calc (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e ≤ (2 * ((e' + 1) ^ 2 * (H' + 1)) ^ 2) ^ e := by gcongr
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) he

theorem primrec_criticalValueHeightBound : Primrec₂ criticalValueHeightBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2 : Primrec fun _ : ℕ × ℕ => 2 := Primrec.const 2
  exact hPowPrimrec.comp (Primrec.nat_mul.comp h2 (hPowPrimrec.comp (Primrec.nat_mul.comp
    (hPowPrimrec.comp (Primrec.succ.comp Primrec.fst) h2) (Primrec.succ.comp Primrec.snd)) h2)) Primrec.fst

private lemma aeval_resultant_derivative_eq_prod (p : ℚ[X]) (w : ℂ) :
    aeval w (resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree p.natDegree) =
      ((derivative p).map (algebraMap ℚ ℂ)).leadingCoeff ^ p.natDegree *
        (((derivative p).map (algebraMap ℚ ℂ)).roots.map fun z => w - aeval z p).prod := by
  have h1 : ((derivative p).map C).map (aeval w).toRingHom = (derivative p).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h2 : (C X - p.map C).map (aeval w).toRingHom = C w - p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_sub, map_C, Polynomial.map_map]
    congr 1
    · simp
    · congr 1
      exact RingHom.ext_rat _ _
  have hdeg : (C w - p.map (algebraMap ℚ ℂ)).natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  have key := resultant_map_map ((derivative p).map C) (C X - p.map C)
    (derivative p).natDegree p.natDegree (aeval w).toRingHom
  have hr := resultant_eq_prod_eval ((derivative p).map (algebraMap ℚ ℂ)) _ _ hdeg (IsAlgClosed.splits _)
  rw [natDegree_map] at hr
  rw [h1, h2, hr] at key
  rw [show aeval w _ = (aeval w).toRingHom _ from rfl, ← key]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [eval_map_algebraMap]

private lemma norm_eval_le_of_coeff_bound2 {q : ℤ[X]} {n H : ℕ} (hn : q.natDegree ≤ n) (hH : ∀ i, |q.coeff i| ≤ (H : ℤ))
    (z : ℂ) : ‖(q.map (Int.castRingHom ℂ)).eval z‖ ≤ (n + 1) * H * max 1 ‖z‖ ^ n := by
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hn)) z]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), ‖(q.map (Int.castRingHom ℂ)).coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (n + 1), (H : ℝ) * max 1 ‖z‖ ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, coeff_map, eq_intCast, Complex.norm_intCast]
        gcongr
        · exact_mod_cast hH i
        · calc ‖z‖ ^ i ≤ max 1 ‖z‖ ^ i := by gcongr; exact le_max_right _ _
            _ ≤ max 1 ‖z‖ ^ n :=
              pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = _ := by simp; ring_nf

theorem exists_critical_value_polynomial {p : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hp : IntegralPolynomialSize p e H) :
    ∃ χ : ℚ[X], χ ≠ 0 ∧ IntegralPolynomialSize χ e (criticalValueHeightBound e H) ∧
      (∀ w : ℂ, aeval w χ = 0 → ∃ z : ℂ, aeval z (derivative p) = 0 ∧ w = aeval z p) ∧
      ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) χ = 0 := by
  classical
  obtain ⟨hpe, hpc⟩ := hp
  obtain ⟨q, hq⟩ := (mem_lifts (f := Int.castRingHom ℚ) p).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) p).2 fun i => by
    obtain ⟨z, -, hz⟩ := hpc i
    exact ⟨z, by simpa using hz⟩)
  have hCoeffAbs : ∀ i, |q.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, hInput5⟩ := hpc i
    rw [← hq, coeff_map, eq_intCast, Int.cast_inj] at hInput5
    rwa [hInput5] at hz
  set n := p.natDegree with hn
  have hBranchBound : q.natDegree = n := by
    rw [hn, ← hq, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  set Q : ℂ[X] := q.map (Int.castRingHom ℂ) with hQ
  have hpQ : p.map (algebraMap ℚ ℂ) = Q := by
    rw [← hq, Polynomial.map_map]
    congr 1
  set P' : ℂ[X] := (derivative p).map (algebraMap ℚ ℂ) with hP'
  have hP'Q : P' = derivative Q := by rw [hP', ← hpQ, derivative_map]
  have hpPrimeNeZero : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have hPolyNeZero : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hpPrimeNeZero
  have hlc : P'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hPolyNeZero
  have hpz : ∀ z : ℂ, aeval z p = Q.eval z := fun z => by rw [← eval_map_algebraMap, hpQ]
  set s := P'.roots.map fun z => aeval z p with hs
  set criticalValuePoly : ℂ[X] := C (P'.leadingCoeff ^ n) * (s.map fun a => X - C a).prod with hChiSpec2
  set criticalResultant : ℤ[X] := resultant ((derivative q).map C) (C X - q.map C) (derivative p).natDegree n
  set χ : ℚ[X] := resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree n with hχ
  have hChiSpec8 : criticalResultant.map (Int.castRingHom ℚ) = χ := by
    have hφ : (mapRingHom (Int.castRingHom ℚ)).comp (C : ℤ →+* ℤ[X]) =
        (C : ℚ →+* ℚ[X]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [← coe_mapRingHom, ← resultant_map_map, Polynomial.map_map, Polynomial.map_sub,
      Polynomial.map_map, hφ, ← Polynomial.map_map, ← Polynomial.map_map, map_C, coe_mapRingHom, map_X,
      ← derivative_map, hq]
  have hMapEq12 : χ.map (algebraMap ℚ ℂ) = criticalValuePoly := by
    refine Polynomial.funext fun w => ?_
    rw [eval_map_algebraMap, hχ, aeval_resultant_derivative_eq_prod, hChiSpec2, eval_mul, eval_C, eval_multiset_prod, hs,
      Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z _ => by simp
  have hResultantMapComplex : criticalResultant.map (Int.castRingHom ℂ) = criticalValuePoly := by
    rw [← hMapEq12, ← hChiSpec8, Polynomial.map_map]
    congr 1
  have hCriticalPolyNeZero : criticalValuePoly ≠ 0 := mul_ne_zero (by simpa using pow_ne_zero _ hlc)
    (Multiset.prod_ne_zero fun h => by
      obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
      exact X_sub_C_ne_zero a ha)
  have hChiNeZero : χ ≠ 0 := fun h => hCriticalPolyNeZero (by rw [← hMapEq12, h, Polynomial.map_zero])
  have hcard : Multiset.card s ≤ n - 1 := by
    rw [hs, Multiset.card_map]
    exact (card_roots' _).trans (by rw [hP', natDegree_map]; exact natDegree_derivative_le p)
  have hdeg : χ.natDegree ≤ n - 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), hMapEq12, hChiSpec2]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hcard)
  have hOneLeH : (1 : ℝ) ≤ H := by
    obtain ⟨z, hz, hInput5⟩ := hpc n
    have : p.coeff n ≠ 0 := leadingCoeff_ne_zero.2 (fun h => by rw [hn, h, natDegree_zero] at hp1; omega)
    have hZero : z ≠ 0 := fun h => this (by rw [← hInput5, h, Int.cast_zero])
    exact_mod_cast (Int.one_le_abs hZero).trans hz
  set m : ℝ := (P'.roots.map fun z => max 1 ‖z‖).prod with hm
  have hM : criticalValuePoly.mahlerMeasure ≤ ((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n := by
    have hVal2 : criticalValuePoly.mahlerMeasure = ‖P'.leadingCoeff‖ ^ n * (P'.roots.map fun z => max 1 ‖aeval z p‖).prod := by
      rw [hChiSpec2, mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
        Multiset.map_map, hs, Multiset.map_map, norm_pow]
      simp [Function.comp_def, mahlerMeasure_X_sub_C]
    have hRoot5 : (P'.roots.map fun z => max 1 ‖aeval z p‖).prod ≤ ((n + 1) * H) ^ Multiset.card s * m ^ n := by
      calc _ ≤ (P'.roots.map fun z => ((n + 1) * H : ℝ) * max 1 ‖z‖ ^ n).prod := by
            refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun z _ => max_le ?_ ?_
            · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (le_max_left _ _))
            · rw [hpz]; exact_mod_cast norm_eval_le_of_coeff_bound2 hBranchBound.le hCoeffAbs z
        _ = _ := by rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
              Multiset.prod_replicate, hs, Multiset.card_map]
    have hAux8 : P'.mahlerMeasure ≤ n * (n * H) := by
      refine (mahlerMeasure_le_sum_norm_coeff P').trans ?_
      rw [sum_over_range' P' (fun _ => norm_zero) n
        (by rw [hP', natDegree_map]; exact (natDegree_derivative_le p).trans_lt (by omega))]
      refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * H) fun i hi => ?_).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [hP'Q, coeff_derivative, hQ, coeff_map, eq_intCast, norm_mul, Complex.norm_intCast]
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      calc |(q.coeff (i + 1) : ℝ)| * ‖(i : ℂ) + 1‖ ≤ H * n := by
            gcongr
            · exact_mod_cast hCoeffAbs (i + 1)
            · exact (norm_add_le _ _).trans (by simpa using hi)
        _ = n * H := mul_comm _ _
    calc criticalValuePoly.mahlerMeasure ≤ ‖P'.leadingCoeff‖ ^ n * (((n + 1) * H) ^ Multiset.card s * m ^ n) := by
          rw [hVal2]; gcongr
      _ = ((n + 1) * H) ^ Multiset.card s * P'.mahlerMeasure ^ n := by
          rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, ← hm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mahlerMeasure_nonneg _) hAux8 n) (by positivity)
  refine ⟨χ, hChiNeZero, ⟨hdeg.trans (by omega), fun i => ⟨criticalResultant.coeff i, ?_, by rw [← hChiSpec8,
      coeff_map, eq_intCast]⟩⟩, ?_, ?_⟩
  ·
    have hc : |(criticalResultant.coeff i : ℝ)| ≤ 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) := by
      rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, hResultantMapComplex]
      refine (norm_coeff_le_choose_mul_mahlerMeasure i criticalValuePoly).trans (mul_le_mul ?_ hM
        (mahlerMeasure_nonneg _) (by positivity))
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)))
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((e : ℝ) + 1) ^ 2 * (H + 1) := ⟨_, rfl⟩
    have hNonzero : (n : ℝ) ≤ e := by exact_mod_cast hpe
    have he0 : (0 : ℝ) ≤ e := by positivity
    have hnNonneg : (0 : ℝ) ≤ n := by positivity
    have hE : (n : ℝ) + 1 ≤ (e + 1) ^ 2 := by nlinarith
    have hEPrime : (n : ℝ) * n ≤ (e + 1) ^ 2 := by nlinarith
    have hYBound : 1 ≤ Y := hY ▸ one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    have hK : ((n : ℝ) + 1) * H ≤ Y := hY ▸ mul_le_mul hE (by linarith) (by positivity) (by positivity)
    have hK' : (n : ℝ) * (n * H) ≤ Y := by
      rw [← mul_assoc, hY]; exact mul_le_mul hEPrime (by linarith) (by positivity) (by positivity)
    have hb : 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) ≤ (2 * Y ^ 2 : ℝ) ^ e := by
      calc _ ≤ (2 : ℝ) ^ e * (Y ^ e * Y ^ e) := by
            gcongr
            · exact (pow_le_pow_left₀ (by positivity) hK _).trans (pow_le_pow_right₀ hYBound (by omega))
            · exact (pow_le_pow_left₀ (by positivity) hK' _).trans (pow_le_pow_right₀ hYBound hpe)
        _ = _ := by ring
    have : |(criticalResultant.coeff i : ℝ)| ≤ (criticalValueHeightBound e H : ℝ) := by
      unfold criticalValueHeightBound; push_cast; exact hc.trans (hY ▸ hb)
    exact_mod_cast this
  · intro w hw
    rw [hχ, aeval_resultant_derivative_eq_prod, mul_eq_zero, or_iff_right (pow_ne_zero _ hlc), Multiset.prod_eq_zero_iff] at hw
    obtain ⟨z, hz, hwz⟩ := Multiset.mem_map.1 hw
    refine ⟨z, ?_, sub_eq_zero.1 hwz⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots hPolyNeZero).1 hz
  · intro z hz
    rw [hχ, aeval_resultant_derivative_eq_prod]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, ?_, sub_self _⟩))
    rw [mem_roots hPolyNeZero, IsRoot, eval_map_algebraMap]
    exact hz

end ArithmeticResults
