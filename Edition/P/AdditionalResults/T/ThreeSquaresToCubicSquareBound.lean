/- Reading edition
Bounds heights of solutions of y² = a(x−e1)(x−e2)(x−e3) over number fields by inducting on
how many twisted factors are nonsquare, starting from the case where all three differences
are squares, with computable monotone constants.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements
public import P.Consequences.T.ThreeRootDescentHeightBound
import P.Consequences.B.BoundedPowerClassRepresentatives
import P.Consequences.D.DiscriminantBoundViaGenerator

@[expose] public section

namespace ReciprocalBoundConsequences

open StatementData ArithmeticResults Polynomial
open NumberField IsDedekindDomain Module

def cubicSquareConst (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def twistStepConst (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma cubicSquareConst_eq (c : ℕ → ℕ) (d : ℕ) :
    cubicSquareConst c d = 37 * twistStepConst (twistStepConst (twistStepConst c)) d + 1 := rfl

private lemma twistStepConst_mono {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    twistStepConst b n ≤ twistStepConst b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem cubicSquareConst_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    cubicSquareConst c d ≤ cubicSquareConst c' d := by
  rw [cubicSquareConst_eq, cubicSquareConst_eq]
  have h3 := twistStepConst_mono (twistStepConst_mono (twistStepConst_mono h)) d
  omega

private lemma twistStepConst_computable {b : ℕ → ℕ} (hb : Computable b) :
    Computable (twistStepConst b) := by
  have hAdd2 : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (hAdd2.comp hb (hb.comp h2))
    (hAdd2.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (hAdd2.comp Computable.id (Computable.const 1))))

theorem cubicSquareConst_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable (cubicSquareConst c) := by
  have h := twistStepConst_computable (twistStepConst_computable (twistStepConst_computable hc))
  have e : cubicSquareConst c = fun d => 37 * twistStepConst (twistStepConst (twistStepConst c)) d + 1 :=
    funext (cubicSquareConst_eq c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_le_one_of_isIntegral (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma sIntegral_sub_integral {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : IsSIntegral S x) (he : IsIntegral ℤ e) : IsSIntegral S (x - e) := fun v hWitness =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v hWitness) (valuation_le_one_of_isIntegral v he))

private lemma log_abs_discr_nonneg10 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma one_le_valuation_sub_of_unit_diff {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma locally_square_of_sq_eq_mul {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    HasPowerValuationsOutside T 2 z₁ := by
  intro v hWitness
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v hWitness
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', hTLe⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 hTLe]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def twistedSquaresBound (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → IsSIntegral T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + normalizedLogNormSum T + ∑ i, ht (k i))

private lemma twistedSquaresBound_zero {c : ℕ → ℕ} (hS : threeSquaresFamily c) (n : ℕ) :
    twistedSquaresBound 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have hkBound5 : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, hkBound5 i, one_mul]
  have hBetaT : ∀ i, IsSIntegral T (β i) := fun i =>
    IsSIntegral.of_pow2 two_pos (by rw [hβ i]; exact sIntegral_sub_integral hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hBetaT 0) (hBetaT 1) (hBetaT 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := log_abs_discr_nonneg10 K
  have hT := normalized_log_norm_nonneg T
  have heBound2 : ∀ i, 0 ≤ ht (e i) := fun i => ht_nonneg _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => ht_nonneg _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        normalizedLogNormSum T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma twistedSquaresBound_succ {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, twistedSquaresBound j n (b n)) (n : ℕ) :
    twistedSquaresBound (j + 1) n (twistStepConst b n) := by
  have hD := simple_extension_discriminant_bound
  have hcast : (twistStepConst b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [twistStepConst]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have hDAux4 := log_abs_discr_nonneg10 K
  have hT := normalized_log_norm_nonneg T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => ht_nonneg _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => ht_nonneg _
  by_cases imported_bound_spec : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (imported_bound_spec i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + normalizedLogNormSum T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at imported_bound_spec
  obtain ⟨i₀, hi₀⟩ := imported_bound_spec
  obtain ⟨L, _, _, _, ρ, hρ, hadj, hdeg⟩ :=
    exists_root_extension_degree_le (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at hdeg
  have hRhoEstimate : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have hnBound : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, hRhoEstimate]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have hCardCast : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have hInjective : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : IsSIntegral (primesAbove L T) (algebraMap K L x) := hx.algebraMap2
  have hTLe4 := normalized_log_norm_nonneg (primesAbove L T)
  have hDL := log_abs_discr_nonneg10 L
  have hEPrime : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [height_algebraMap_eq]
  have hSumHeightLe2 : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, ht_one]
      exact ht_nonneg _
    · simp only [k', Function.update_of_ne hi, height_algebraMap_eq, le_refl]
  have hSumHeightNonneg : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => ht_nonneg _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + normalizedLogNormSum (primesAbove L T) + ∑ i, ht (k' i)) := by
    have hB2 : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        normalizedLogNormSum (primesAbove L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [hnBound, hm, mul_one]) (primesAbove L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe hInjective hx' hk' hCardCast).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hB2
    · refine (h₂ L (by rw [hnBound, hm, mul_comm]) (primesAbove L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe hInjective hx' hk' hCardCast).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hB2
  have hRhoHeight : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := ht_pow ρ 2
    rw [hRhoEstimate, height_algebraMap_eq] at h2
    have := ht_nonneg ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => ht_nonneg _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have hRhoPos := ht_nonneg ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg hnNonneg hRhoPos, mul_nonneg (mul_nonneg hnNonneg hnNonneg) hRhoPos]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [height_algebraMap_eq, hEPrime] at hL
  have hNormSumLe := normalized_log_norm_primesAbove_le (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + normalizedLogNormSum T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have hAuxBound : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have hInvPow8 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have hB2 : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + normalizedLogNormSum (primesAbove L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left hB2 (by linarith)
    _ = _ := by ring


theorem cubic_square_family_of_three_squares {c : ℕ → ℕ} (hc : threeSquaresFamily c) :
    cubicSquareFamily (cubicSquareConst c) := by
  intro d
  have hR := bounded_power_class_representative
  have hPCubeBound : twistedSquaresBound 3 d (twistStepConst (twistStepConst (twistStepConst c)) d) :=
    twistedSquaresBound_succ (twistedSquaresBound_succ (twistedSquaresBound_succ (twistedSquaresBound_zero hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ twistedSquaresBound 3 d c' ∧
      ((cubicSquareConst c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, hPCubeBound, by rw [cubicSquareConst_eq]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ heThreeEq h12 h13 h23 hx hy heq
  have hD0 := log_abs_discr_nonneg10 F
  have hS0 := normalized_log_norm_nonneg S
  have ha0 := ht_nonneg a
  have hErrNonneg1 := ht_nonneg e₁
  have hETwo2 := ht_nonneg e₂
  have hHeightEThreeNonneg := ht_nonneg e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + normalizedLogNormSum S with hB
  have hB1 : 1 ≤ B := by linarith
  have hB3 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ valuationSupport a ∪ valuationSupport (e₁ - e₂) ∪ valuationSupport (e₁ - e₃) ∪
    valuationSupport (e₂ - e₃) with hTDef
  have hy0 : y ≠ 0 := by
    have hNonzero : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact hNonzero (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v hWitness
    simp only [hTDef, Finset.mem_union, not_or] at hWitness
    obtain ⟨⟨⟨⟨hMem, hva⟩, hValEq25⟩, hRatioUnit⟩, hLastPair⟩ := hWitness
    exact ⟨not_not.mp ((mem_valuationSupport_iff ha).not.mp hva), sIntegral_sub_integral hx he₁ v hMem,
      sIntegral_sub_integral hx he₂ v hMem, sIntegral_sub_integral hx heThreeEq v hMem,
      not_not.mp ((mem_valuationSupport_iff (sub_ne_zero.mpr h12)).not.mp hValEq25),
      not_not.mp ((mem_valuationSupport_iff (sub_ne_zero.mpr h13)).not.mp hRatioUnit),
      not_not.mp ((mem_valuationSupport_iff (sub_ne_zero.mpr h23)).not.mp hLastPair)⟩
  have hPowerValOne : HasPowerValuationsOutside T 2 (x - e₁) := locally_square_of_sq_eq_mul hy0 heq fun v hWitness => by
    obtain ⟨hva, h1, h2, h3, isIndex_prod_components, hNe13, -⟩ := hloc v hWitness
    exact ⟨hva, h1, h2, h3, fun hl => ⟨one_le_valuation_sub_of_unit_diff isIndex_prod_components hl,
        one_le_valuation_sub_of_unit_diff hNe13 hl⟩⟩
  have hPowerValTwo : HasPowerValuationsOutside T 2 (x - e₂) :=
    locally_square_of_sq_eq_mul (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v hWitness => by
        obtain ⟨hva, h1, h2, h3, isIndex_prod_components, -, hNe23⟩ := hloc v hWitness
        rw [Valuation.map_sub_swap] at isIndex_prod_components
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨one_le_valuation_sub_of_unit_diff isIndex_prod_components hl, one_le_valuation_sub_of_unit_diff hNe23 hl⟩⟩
  have hPowerValThree : HasPowerValuationsOutside T 2 (x - e₃) :=
    locally_square_of_sq_eq_mul (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v hWitness => by
        obtain ⟨hva, h1, h2, h3, -, hNe13, hNe23⟩ := hloc v hWitness
        rw [Valuation.map_sub_swap] at hNe13 hNe23
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨one_le_valuation_sub_of_unit_diff hNe13 hl, one_le_valuation_sub_of_unit_diff hNe23 hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, hBetaOneSpec⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) hPowerValOne
  obtain ⟨k₂, β₂, -, hk₂, -, hBetaTwoSpec⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) hPowerValTwo
  obtain ⟨k₃, β₃, -, hk₃, -, hBetaThreeSpec⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) hPowerValThree
  norm_num at hBetaOneSpec hBetaTwoSpec hBetaThreeSpec
  have hxScale : IsSIntegral T x := fun v hWitness => hx v fun h => hWitness (by simp [hTDef, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj hxScale
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := normalized_log_norm_union_le (S ∪ valuationSupport a ∪ valuationSupport (e₁ - e₂) ∪
      valuationSupport (e₁ - e₃)) (valuationSupport (e₂ - e₃))
    have hLeMul3 := normalized_log_norm_union_le (S ∪ valuationSupport a ∪ valuationSupport (e₁ - e₂))
      (valuationSupport (e₁ - e₃))
    have hLeU := normalized_log_norm_union_le (S ∪ valuationSupport a) (valuationSupport (e₁ - e₂))
    have u4 := normalized_log_norm_union_le S (valuationSupport a)
    have p1 := support_log_norm_le_twice_ht a
    have p2 := support_log_norm_le_twice_ht (e₁ - e₂)
    have hStep16 := support_log_norm_le_twice_ht (e₁ - e₃)
    have hSucc := support_log_norm_le_twice_ht (e₂ - e₃)
    linarith
  have hPairAux11 := ht_sub_le e₁ e₂
  have hPair13 := ht_sub_le e₁ e₃
  have hPair23_2 := ht_sub_le e₂ e₃
  have hLogTwo := Real.log_two_lt_d9
  have hLogAbsDiscr : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have hT0 := normalized_log_norm_nonneg T
  have hBSub : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + normalizedLogNormSum T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left hBSub hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end ReciprocalBoundConsequences
