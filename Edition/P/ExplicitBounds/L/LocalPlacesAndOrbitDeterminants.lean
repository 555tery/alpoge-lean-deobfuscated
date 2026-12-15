/- Reading edition
Develops valuation identities under automorphisms and field embeddings, controls
exceptional primes and unit corrections, and derives finite and archimedean estimates for
orbit determinants.
-/

import P.ExplicitBounds.G.GaloisLocalGlobalStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.IdealPrimes
open NumberField IsDedekindDomain

namespace LocalOrbitDeterminants

section IdealPrimes
variable {L : Type} [Field L] [NumberField L]

theorem valuation_nat_cast_le_one (w : Construction6.FinitePlace3 L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuation_nat_lt_one_iff_mem (w : Construction6.FinitePlace3 L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem nat_not_mem_of_coprime {w : Construction6.FinitePlace3 L} {q m : ℕ} (hw : Construction6.LiesAbovePrime w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem exists_lies_over_prime {q : ℕ} (hq : q.Prime) : ∃ w : Construction6.FinitePlace3 L, Construction6.LiesAbovePrime w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem valuation_order_prime_pos {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) : 0 <
    Construction6.negLogValuation w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuation_nat_lt_one_iff_mem w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [Construction6.negLogValuation]
  linarith

theorem order_zero_of_valuation_eq_one3 {w : Construction6.FinitePlace3 L} {y : L} (h : w.valuation L y = 1) :
    Construction6.negLogValuation w y = 0 := by
  simp [Construction6.negLogValuation, h]

theorem order_nonneg_of_valuation_le_one {w : Construction6.FinitePlace3 L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    Construction6.negLogValuation w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [Construction6.negLogValuation, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [Construction6.negLogValuation]
  linarith

theorem one_lt_valuation_of_order_neg {w : Construction6.FinitePlace3 L} {y : L} (h : Construction6.negLogValuation w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (order_nonneg_of_valuation_le_one (not_lt.1 h')) (not_le.2 h)

theorem normalized_order_nonneg {w : Construction6.FinitePlace3 L} {q : ℕ} {y : L} (hw : Construction6.LiesAbovePrime w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    Construction6.normalizedOrder w q y :=
  div_nonneg (by exact_mod_cast order_nonneg_of_valuation_le_one h) (by exact_mod_cast (valuation_order_prime_pos hw).le)

theorem valuation_ne_one_of_norm_order_ne {w : Construction6.FinitePlace3 L} {q : ℕ} {y : L} (h :
    Construction6.normalizedOrder w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [Construction6.normalizedOrder, order_zero_of_valuation_eq_one3 h1] at h

theorem not_lt_of_same_exp_thresholds {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have hbNeZero : b ≠ 0 := ne_bot_of_gt hab
  have hLogNonpos : b.log ≤ 0 := by
    rw [← WithZero.exp_log hbNeZero, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log hbNeZero, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log hbNeZero, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def comapPlace (w : Construction6.FinitePlace3 L) : Construction6.FinitePlace3 L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem int_valuation_comap_place (w : Construction6.FinitePlace3 L) (r : 𝓞 L) :
    (comapPlace g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (comapPlace g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (comapPlace g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (comapPlace g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((comapPlace g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (not_lt_of_same_exp_thresholds (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (not_lt_of_same_exp_thresholds ((comapPlace g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem valuation_comap_place (w : Construction6.FinitePlace3 L) (y : L) : (comapPlace g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, int_valuation_comap_place, int_valuation_comap_place]

theorem valuation_order_comap_place (w : Construction6.FinitePlace3 L) (y : L) : Construction6.negLogValuation (comapPlace g w) y
    = Construction6.negLogValuation w (g y) := by
  simp [Construction6.negLogValuation, valuation_comap_place]

theorem normalized_order_comap_place (w : Construction6.FinitePlace3 L) (q : ℕ) (y : L) : Construction6.normalizedOrder
    (comapPlace g w) q y = Construction6.normalizedOrder w q (g y) := by
  simp [Construction6.normalizedOrder, valuation_order_comap_place]

theorem lies_over_comap_place {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) :
    Construction6.LiesAbovePrime (comapPlace g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuation_nat_lt_one_iff_mem, valuation_comap_place, map_natCast]
  exact (valuation_nat_lt_one_iff_mem w q).2 hw.2

section ImportedBelow
variable {F : Type} [Field F] [NumberField F]

theorem exists_range_eq_approxClosure (τ : F →ₐ[ℚ] L) {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime
    w q) :
    ∃ P : Construction6.FinitePlace3 F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have hNonzero : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : Construction6.FinitePlace3 F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, hNonzero⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem valuation_eq_one_iff_not_lt_and_inv_not_lt {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuation_eq_one_iff_of_restriction {P : Construction6.FinitePlace3 F} {w : Construction6.FinitePlace3 L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [valuation_eq_one_iff_not_lt_and_inv_not_lt _ hy, valuation_eq_one_iff_not_lt_and_inv_not_lt _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrank_le_card_aut_of_embedding [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def embeddingPermutation {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem aut_apply_embedding {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (embeddingPermutation σ γ i) y := by
  simp [embeddingPermutation]

end ImportedBelow

theorem valuation_eq_one_of_pow_eq_one {w : Construction6.FinitePlace3 L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem inertia_fixes_coprime_root {w : Construction6.FinitePlace3 L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    Construction6.LiesAbovePrime w q) (hγ : Construction6.isInInertia w γ)
    (hN : Nat.Coprime q N) (hNNeZero4 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have hZetaNeZero : ζ ≠ 0 := by
    rintro rfl
    simp [hNNeZero4] at hζ
  by_contra hNonzero
  set δ := γ ζ / ζ with hδ
  have hDeltaPow : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => hNonzero ((div_eq_one_iff_eq hZetaNeZero).1 h)
  have hValLtOne : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuation_eq_one_of_pow_eq_one hNNeZero4 hζ, div_one]
    exact hγ ζ (valuation_eq_one_of_pow_eq_one hNNeZero4 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, hDeltaPow]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) hValLtOne
    rw [valuation_eq_one_of_pow_eq_one hNNeZero4 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hDeltaPow, one_pow])]
  exact nat_not_mem_of_coprime hw hN ((valuation_nat_lt_one_iff_mem w N).1 hlt)

def normalizedAdicBase2 (w : Construction6.FinitePlace3 L) (q : ℕ) : NNReal := ⟨Real.exp (1 / Construction6.negLogValuation w
    (q : L)), (Real.exp_pos _).le⟩

theorem one_lt_normalized_adic_base {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) : 1 <
    normalizedAdicBase2 w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / Construction6.negLogValuation w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast valuation_order_prime_pos hw)))

theorem neg_log_adic_eq_normalized_order {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (one_lt_normalized_adic_base hw) y) = Construction6.normalizedOrder w q y := by
  have hWitness : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_normalized_adic_base hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hWitness, NNReal.coe_zpow]
  have h1 : (WithZero.unzero hWitness).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero hWitness]
    rfl
  rw [h1, Real.log_zpow, show ((normalizedAdicBase2 w q : NNReal) : ℝ) = Real.exp (1 / Construction6.negLogValuation w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [Construction6.normalizedOrder, Construction6.negLogValuation]
  push_cast
  ring

theorem finite_order_sum_le_local_term {w : Construction6.FinitePlace3 L} {q : ℕ} (hw : Construction6.LiesAbovePrime w q) (z : L) :
    max (Construction6.normalizedOrder w q z) 0 + Construction6.normalizedOrder w q (1 - z) ≤
        Construction6.localValuationContribution (Construction6.normalizedOrder w q) z := by
  unfold Construction6.localValuationContribution
  rcases le_or_gt 0 (Construction6.normalizedOrder w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -Construction6.normalizedOrder w q z ≤ 0)]
    linarith [le_max_left (Construction6.normalizedOrder w q (1 - z)) 0]
  have hNeg : Construction6.negLogValuation w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (valuation_order_prime_pos hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact one_lt_valuation_of_order_neg hNeg)
  have h2 : Construction6.normalizedOrder w q (1 - z) = Construction6.normalizedOrder w q z :=
      by simp [Construction6.normalizedOrder, Construction6.negLogValuation, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -Construction6.normalizedOrder w q z)]
  linarith

theorem arch_log_sum_le_local_term (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        Construction6.localValuationContribution (fun y => -Real.log ‖φ y‖) z := by
  unfold Construction6.localValuationContribution
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def nonunitPrimes (y : L) : Set Nat.Primes := {q | ∃ w : Construction6.FinitePlace3 L, Construction6.LiesAbovePrime w q
    ∧ w.valuation L y ≠ 1}

theorem finite_nonunit_primes_of_ne_zero {y : L} (hy : y ≠ 0) : (nonunitPrimes y).Finite := by
  have hsub : nonunitPrimes y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | Construction6.LiesAbovePrime w q} := by
    rintro q ⟨w, hw, hWitness⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne hWitness with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra hNonzero
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => hNonzero (Subtype.ext h)
  exact nat_not_mem_of_coprime hq hc hq'.2

theorem normalized_order_zero_off_exceptional {y : L} {w : Construction6.FinitePlace3 L} {q : Nat.Primes} (hw :
    Construction6.LiesAbovePrime w q)
    (hq : q ∉ nonunitPrimes y) :
    Construction6.normalizedOrder w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, valuation_ne_one_of_norm_order_ne h⟩

def unitRamificationCorrection (w : Construction6.FinitePlace3 L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem unit_ramification_correction_nonneg (w : Construction6.FinitePlace3 L) (y : L) (e : ℕ) :
    0 ≤ unitRamificationCorrection w y e := by
  unfold unitRamificationCorrection
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem nonunit_base_indicator_le_one {d s : ℕ} (ζ : L) (x : Fin d → L) (w : Construction6.FinitePlace3 L) (H : Fin s
    → Construction6.OrbitIndex d) :
    Construction6.nonunitIndicator ζ x w H ≤ 1 := by
  unfold Construction6.nonunitIndicator
  split_ifs <;> norm_num

omit [NumberField L] in
theorem base_ne_zero_of_det_ne_zero {d s : ℕ} {ζ : L} {x : Fin d → L} {inducedMap : Fin d → Fin s → L}
    {H : Fin s → Construction6.OrbitIndex d}
    (hIndexJ : Construction6.dependentJacobianDet ζ x inducedMap H ≠ 0) (a : Fin s) : (H a).base_proof ζ x ≠ 0 := by
  intro h
  apply hIndexJ
  unfold Construction6.dependentJacobianDet
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end IdealPrimes

theorem exists_finite_orbit_det_bound (hFrob4 : Construction6.inertiaGeneratorExistsAboveGroupOrder) (hFI :
    ExponentStages.invariantValuationIntegral)
    (hIP : Construction6.inertiaGeneratorPowFixesSubfield) (hIndep38 : Construction6.LocalDeterminantBound)
    (hSieve : Construction6.ArchimedeanDeterminantBound) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : Construction6.ForGenericSequence ζ (fun i => σ i x₀) inducedMap) (hDetNeZero9 : (Matrix.of fun a => inducedMap (A a)).det ≠ 0)
    (hDLeCard : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : Construction6.FinitePlace3 L} {q : ℕ} (hW : Construction6.LiesAbovePrime
        W q) (P : Fin d → Construction6.FinitePlace3 F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → Construction6.OrbitIndex d, (Construction6.dependentJacobianDet ζ
        (fun i => σ i x₀) inducedMap H ≠ 0 ∧ (∀ a, (H a).isAdmissibleKind) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, Construction6.GeneratesLocalSubgroup W γ ∧ Construction6.FixesRootAndPermutesCoordinates ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (Construction6.localValuationContribution (Construction6.normalizedOrder W q) (σ (A a) x₀) -
          unitRamificationCorrection W (σ (A a) x₀)
          (Construction6.negLogValuation (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + Construction6.normalizedOrder W q
            (d.factorial : L)) + 1 else 0) -
        Construction6.normalizedOrder W q (Matrix.of fun a => inducedMap (A a)).det ≤
      -Construction6.normalizedOrder W q (Construction6.dependentJacobianDet ζ
          (fun i => σ i x₀) inducedMap H) - Construction6.nonunitIndicator ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, hIndexJ, hineq⟩ := hSieve L ζ (fun i => σ i x₀) inducedMap A
        (W.adicAbv (one_lt_normalized_adic_base hW)) hgen.ne hDetNeZero9
    refine ⟨H, ⟨hIndexJ, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have hSumEq : ∑ a, Construction6.localValuationContribution
        (fun y => -Real.log (W.adicAbv (one_lt_normalized_adic_base hW) y)) (σ (A a) x₀) =
        ∑ a, Construction6.localValuationContribution (Construction6.normalizedOrder W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold Construction6.localValuationContribution
      dsimp only
      rw [neg_log_adic_eq_normalized_order hW (hgen.ne _).1, neg_log_adic_eq_normalized_order hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (one_lt_normalized_adic_base hW) ((d.factorial : ℕ) : L)) =
        -Construction6.normalizedOrder W q (d.factorial : L) := by
      rw [← neg_log_adic_eq_normalized_order hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (one_lt_normalized_adic_base hW) (Matrix.of fun a => inducedMap (A a)).det) =
        Construction6.normalizedOrder W q (Matrix.of fun a => inducedMap (A a)).det := neg_log_adic_eq_normalized_order hW hDetNeZero9
    have hJ' : Real.log (W.adicAbv (one_lt_normalized_adic_base hW) (Construction6.dependentJacobianDet ζ
        (fun i => σ i x₀) inducedMap H)) =
        -Construction6.normalizedOrder W q (Construction6.dependentJacobianDet ζ (fun i => σ i x₀) inducedMap H) := by
      rw [← neg_log_adic_eq_normalized_order hW hIndexJ]
      ring
    rw [hSumEq, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (Construction6.localValuationContribution (Construction6.normalizedOrder W q) (σ (A a) x₀) -
        unitRamificationCorrection W (σ
        (A a) x₀)
        (Construction6.negLogValuation (P (A a)) (q : F)).toNat) ≤ ∑ a, Construction6.localValuationContribution
            (Construction6.normalizedOrder W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [unit_ramification_correction_nonneg W (σ (A a) x₀)
                                        (Construction6.negLogValuation (P (A a)) (q : F)).toNat]
    linarith [nonunit_base_indicator_le_one ζ (fun i => σ i x₀) W H]
  · have hCardLt : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := hFrob4 L W q hW hCardLt
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have hConj : Construction6.FixesRootAndPermutesCoordinates ζ (fun i => σ i x₀) γ (embeddingPermutation σ γ) :=
      ⟨inertia_fixes_coprime_root hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          aut_apply_embedding σ γ i x₀⟩
    have hPq : ∀ i, Construction6.LiesAbovePrime (P i) q := fun i =>
        ⟨hW.1, (valuation_nat_lt_one_iff_mem (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuation_nat_lt_one_iff_mem W q).2 hW.2))⟩
    have he : ∀ i, 0 < (Construction6.negLogValuation (P i) (q : F)).toNat ∧ (γ ^ (Construction6.negLogValuation (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := valuation_order_prime_pos (hPq i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, hIndexJ, hineq⟩ := hIndep38 hFI L ζ (fun i => σ i x₀) inducedMap A W q γ (embeddingPermutation σ γ)
      (fun i => (Construction6.negLogValuation (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt hDLeCard hCardLt) hγ hConj he hDetNeZero9
    refine ⟨H, ⟨hIndexJ, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, embeddingPermutation σ γ, hγ, hConj, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, unitRamificationCorrection]
    linarith

theorem exists_arch_orbit_det_bound (hSieve : Construction6.ArchimedeanDeterminantBound) {L : Type} [Field L]
    [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (inducedMap : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hDetNeZero9 : (Matrix.of fun a => inducedMap (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → Construction6.OrbitIndex d, (Construction6.dependentJacobianDet ζ x inducedMap H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).isAdmissibleKind) ∧
      ∑ a, Construction6.localValuationContribution (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => inducedMap (A a)).det‖ ≤
            Real.log ‖φ (Construction6.dependentJacobianDet ζ x inducedMap H)‖ := by
  obtain ⟨H, hH, hIndexJ, hineq⟩ := hSieve L ζ x inducedMap A (NumberField.place φ) hx hDetNeZero9
  refine ⟨H, ⟨hIndexJ, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end LocalOrbitDeterminants
end ArithBounds.ProjectiveEstimates.IdealPrimes
