/- Reading edition
Develops lemmas on valuations valued in WithZero of ℝ ×ₗ ℤ, controlling real and integer
components, then combines derivation and approximation estimates on four-term vectors into
a main obstruction theorem.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace square_step_obstruction

def MatchedCorrectionHypotheses {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ NondegenerateSolution D u ∧ (∃ t, IsDerivativeControlParameter2 S t) ∧
      QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0 ∧ (∀ d, QuadraticCorrectionBounds (S.w d)
      (S.δ d) (q d)) ∧
    ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u ∧ ¬ HasSubmaximalPairing D S.projectedUnitValuation u ∧
        AllPairSumsBelowMax S.projectedUnitValuation u

def approxDefect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)

def parameterOrderBound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (secondaryOrder (S.w d τ))) (max (secondaryOrder (S.w d (τ + 1))) (-secondaryOrder (S.w d τ)))

def stepCompatibility {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DirectionalValuationSystem 2 K F D) (τ : F) : Prop :=
  logDeriv2 D (u 1 / u 3) ≠ 0 ∧
    S.projectedUnitValuation (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) < S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3)) ∧
    S.projectedUnitValuation τ = 1 ∧ S.projectedUnitValuation (τ + 1) = 1

theorem allPairSumsBelowMax_of_forall {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < ArithmeticCore.ValuationComplexes.n746359 w u) (i : Fin 4) :
    w (u i) = ArithmeticCore.ValuationComplexes.n746359 w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : ArithmeticCore.ValuationComplexes.n746359 w u = w (u k) := hk
  have hle : w (u i) ≤ ArithmeticCore.ValuationComplexes.n746359 w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem maxVal_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : ArithmeticCore.ValuationComplexes.n746359 w (u ∘ σ) = ArithmeticCore.ValuationComplexes.n746359 w u := by
  unfold ArithmeticCore.ValuationComplexes.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem blockVector_val_bound_of_coords {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.f670928 D w (u ∘ σ) = ArithmeticCore.DiophantineExamples.f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928 ArithmeticCore.DiophantineExamples.pp
  rw [maxVal_comp_perm w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * logDeriv2 D (u c.1 / u c.2) ^ 7) /
        ArithmeticCore.ValuationComplexes.n746359 w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        logDeriv2 D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / ArithmeticCore.ValuationComplexes.n746359 w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem rescale_pow_seven_identity (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem squareStep_level_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) :
    S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) ^ 7 < max (f670928 D S.projectedUnitValuation u)
        (approxDefect D S.projectedUnitValuation S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, hSetAux, hDataZ, hO⟩ := hS
  have imported_bound_spec := allPairSumsBelowMax_of_forall S.projectedUnitValuation u hO
  have hnot : ∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i u) := fun i h =>
    hDataZ ⟨i, lt_of_lt_of_eq h.1 (by exact blockVector_val_bound_of_coords D S.projectedUnitValuation u (Equiv.swap 1 i.succ))⟩
  have h1 := hSetAux (Equiv.refl _) (auxiliaryExpression D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨imported_bound_spec 0, rfl⟩⟩)
  have ha : ArithmeticCore.ValuationComplexes.n746359 S.projectedUnitValuation u ≠ 0 := by
    rw [← imported_bound_spec 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have hProdBound : S.projectedUnitValuation (∏ i, u i) = ArithmeticCore.ValuationComplexes.n746359 S.projectedUnitValuation u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, imported_bound_spec 0, imported_bound_spec 1, imported_bound_spec 2, imported_bound_spec 3]
    simp only [pow_succ, pow_zero, one_mul]
  have hUnit : nu2 S.projectedUnitValuation u (auxiliaryExpression D S.δ0 q0 u / u 0) =
      (S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold nu2
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hProdBound, imported_bound_spec 0,
      rescale_pow_seven_identity _ _ ha]
  have hR : pairingGrowth D S.projectedUnitValuation S.δ0 u =
      (max (f670928 D S.projectedUnitValuation u) (approxDefect D S.projectedUnitValuation S.δ0 u) ^ 2) ^ 7 := by
    rw [pairingGrowth, dif_neg hDataZ, ← pow_mul]
    rfl
  rw [hUnit, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem val_add_pow_seven_le {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem val_add_pow_seven_lt {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem val_mul_add_pow_seven_le {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have hPowSevenEq : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right hPowSevenEq (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem half_correction_val_bound {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hPow20 : (2 : F) ≠ 0) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have hControl4 : g = 1 + e := by rw [he]; ring
  have hGauge : w g = 1 := by
    rw [hControl4, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at hGauge; exact zero_ne_one hGauge
  have hwTwoNe : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hPow20
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have hBasicBound : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have hqLower : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have hqBound2 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with hDeltaDef2
  set s0 := (Δ + δ 1) / 2 with hs0
  have hQuad : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ hBasicBound)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr hwTwoNe)))
  set hrZeroCond := q g - s0 ^ 2 with hr0
  have hEstimate22 : hrZeroCond = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, hControl4]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' hBasicBound hQuad
      _ < 1 := by rwa [mul_one]
  have hMinorBound : w hrZeroCond < 1 := by
    rw [hEstimate22]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hqBound2)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt hqLower h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, hrZeroCond / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + hrZeroCond by rw [hr0]; ring]; field_simp
  · rw [map_div₀, hGauge, div_one]; exact hQuad
  · rw [map_div₀, map_pow, hGauge, one_pow, div_one]; exact hMinorBound

theorem exists_square_step_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : NondegenerateSolution D u) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF :
        QuadraticCorrectionBounds w δ q) (hO : AllPairSumsBelowMax w u) :
    w (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) ^ 7 ≤ f670928 D w u ^ 2 ∧
    ∃ X : F, w (auxiliaryExpression D δ q u - X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) ^ 7 <
        max (f670928 D w u) (w X ^ 7) ^ 2 ∧
      w (halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (f670928 D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hPow20 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ n746359 w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have hNBound : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hNBound)
  have hle : ∀ i j, w (logDeriv2 D (u i / u j)) ^ 7 ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hPos10 : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (logDeriv2 D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, logDeriv2 D (-u i / u 3) = logDeriv2 D (u i / u 3) := by
    intro i
    unfold logDeriv2
    rw [neg_div, map_neg, neg_div_neg_eq]
  have hPowBound : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (n746359 w u))
    rw [one_mul, div_mul_cancel₀ _ hNBound] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, hFlatRep, hsg, hOneLe14, hgSpec11⟩ := half_correction_val_bound w δ q h2 hPow20 hA hF _ (hPowBound 1)
  obtain ⟨sh, limitForm, hFormula, hNondegE2_2, hhSpec⟩ := half_correction_val_bound w δ q h2 hPow20 hA hF _ (hPowBound 2)
  have hHeightBound3 : auxiliaryExpression D δ q u = halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + hFlatRep) * logDeriv2 D (u 2 / u 3) ^ 2 + (sh ^ 2 + limitForm) * logDeriv2 D (u 1 / u 3) ^ 2 +
      logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) := by
    unfold auxiliaryExpression quadraticSymbol
    rw [hsg, hFormula, hom 1, hom 2]
  set a := logDeriv2 D (u 1 / u 3) with ha
  set c := logDeriv2 D (u 2 / u 3) with hc
  set n := halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have hPowSeven2 : w a ^ 7 ≤ f670928 D w u := hle 1 3
  have hSeventhBound : w c ^ 7 ≤ f670928 D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' hPowSeven2 hSeventhBound
  set X := n + sg * c + sh * a with hX
  set M := max (f670928 D w u) (w X ^ 7) with hM
  have hMBound : 0 < M := lt_of_lt_of_le hPos10 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := hPowSeven2.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := hSeventhBound.trans (le_max_left _ _)
  have hMulEq5 : w X ^ 7 ≤ M := le_max_right _ _
  have hOff2 : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have hMBound7 : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact val_add_pow_seven_le w M _ _ (val_add_pow_seven_le w M _ _ hMulEq5 (hOff2 _ _ hOneLe14 hcM))
      (hOff2 _ _ hNondegE2_2 haM)
  refine ⟨?_, hMBound7⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have hNegProductSmall : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl hOneLe14) hNondegE2_2
      _ < 1 := by rwa [mul_one, mul_one]
  have e3 : auxiliaryExpression D δ q u - X ^ 2 - a * c = hFlatRep * c * c + limitForm * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [hHeightBound3, hX]; ring
  rw [e3]
  refine val_add_pow_seven_lt w _ _ _ ?_ (val_mul_add_pow_seven_le w M _ _ _ hNegProductSmall haM hcM hMBound)
  refine val_add_pow_seven_lt w _ _ _ ?_ (val_mul_add_pow_seven_le w M _ _ _ (h2s _ hNondegE2_2) hMBound7 haM hMBound)
  refine val_add_pow_seven_lt w _ _ _ ?_ (val_mul_add_pow_seven_le w M _ _ _ (h2s _ hOneLe14) hMBound7 hcM hMBound)
  exact val_add_pow_seven_lt w _ _ _ (val_mul_add_pow_seven_le w M _ _ _ hgSpec11 hcM hcM hMBound)
    (val_mul_add_pow_seven_le w M _ _ _ hhSpec haM haM hMBound)

theorem pathApprox_map_zero2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : IsApproximateDerivation2 p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem pathApprox_neg_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := pathApprox_map_zero2 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem val_le_of_sub_le_of_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem blockVector_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  simp [logDeriv2, neg_div_neg_eq]

theorem approx_mul_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  simp only [halfSymbol, symbol]
  ring

theorem approx_error_add_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (hTwoNe2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, hADef⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← hADef] at hm
  have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h = A * logDeriv2 D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [hADef]; ring
    simp only [halfSymbol, symbol, logDeriv2, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, hTwoNe2⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (logDeriv2 D h) ≤ w 2 * (w g * w g') * w (logDeriv2 D h) := mul_le_mul_left hm _
    _ = w (logDeriv2 D h) * (w g * w g' * w 2) := by ac_rfl

theorem approx_error_mul_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (hTwoNe2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
  have h1 := approx_error_add_le D w δ hA hTwoNe2 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := by
    have hn := pathApprox_neg_one_le_two hA
    have e : halfSymbol D δ (-1) h = -(δ (-1) * logDeriv2 D h / 2) := by
      simp only [halfSymbol, symbol, logDeriv2, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hTwoNe2)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (logDeriv2 D h) ≤ w 2 * w (logDeriv2 D h) := mul_le_mul_left hn _
      _ = w (logDeriv2 D h) * w 2 := mul_comm _ _
  have e2 : halfSymbol D δ (-g) h - halfSymbol D δ g h =
      (halfSymbol D δ (-g) h - halfSymbol D δ (-1) h - halfSymbol D δ g h) + halfSymbol D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem approx_error_neg_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (hTwoNe2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ g (-h) - halfSymbol D δ g h) ≤ w (logDeriv2 D g) := by
  have e : halfSymbol D δ g (-h) - halfSymbol D δ g h = -(halfSymbol D δ (-h) g - halfSymbol D δ h g) := by
    rw [approx_mul_identity D δ g (-h), approx_mul_identity D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact approx_error_mul_le D w δ hA hTwoNe2 hh hg

theorem approx_error_sq_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (hTwoNe2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (g / g') h - (halfSymbol D δ g h - halfSymbol D δ g' h)) ≤ w (logDeriv2 D h) := by
  have h1 := approx_error_add_le D w δ hA hTwoNe2 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : halfSymbol D δ (g / g') h - (halfSymbol D δ g h - halfSymbol D δ g' h) =
      -(halfSymbol D δ g h - halfSymbol D δ (g / g') h - halfSymbol D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem approx_error_inv_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (hTwoNe2 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (halfSymbol D δ g (h / h') - (halfSymbol D δ g h - halfSymbol D δ g h')) ≤ w (logDeriv2 D g) := by
  have e : halfSymbol D δ g (h / h') - (halfSymbol D δ g h - halfSymbol D δ g h') =
      -(halfSymbol D δ (h / h') g - (halfSymbol D δ h g - halfSymbol D δ h' g)) := by
    rw [approx_mul_identity D δ g (h / h'), approx_mul_identity D δ g h, approx_mul_identity D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact approx_error_sq_le D w δ hA hTwoNe2 hh hh' hg

theorem val_triple_eq_transfer {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (hDataZ : w Z ≤ M) : w Y ≤ M := by
  have hZero : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact hZero.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ hZero]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left hDataZ _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem stepCompatibility_of_hu {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem square_step_exists_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : NondegenerateSolution D u) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF :
        QuadraticCorrectionBounds w δ q) (hO : AllPairSumsBelowMax w u) :
    approxDefect D w δ u ≤ max (f670928 D w u) (w (halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, hScaleBound13, -⟩, -⟩ := hL
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have imported_bound_spec : ∀ i, w (u i) = n746359 w u := by
    intro i
    have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have hNBound : n746359 w u ≠ 0 := by
    rw [← imported_bound_spec 0]
    exact (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) → n746359 w v = n746359 w u := by
    intro v hWitness
    refine le_antisymm (Finset.sup_le fun i _ => (hWitness i).le) ?_
    rw [← hWitness 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) →
      normalizedRankWeight D w δ v = w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v hWitness
    unfold normalizedRankWeight
    rw [hnA v hWitness, map_mul, map_pow, map_prod]
    simp only [hWitness, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hNBound)
  obtain ⟨E, hEEq⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (logDeriv2 D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ E := fun i j => by
    rw [hEEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have hSeventhPower2 : E ^ 7 ≤ f670928 D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
    have hc' : E = w (logDeriv2 D (u c.1 / u c.2)) := hEEq.trans hc
    have hp : pp D w u c.1 c.2 = w (logDeriv2 D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, imported_bound_spec, imported_bound_spec, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hNBound)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, hMDef⟩ : ∃ M, M = max E (w (halfSymbol D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ M := fun i j => by
    rw [hMDef]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := hNonzero 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (hNonzero i) (hNonzero j)
  have s0 : w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have hIndexJ : w (halfSymbol D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [hMDef, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := approx_error_mul_le D w δ hA hTwoNe2 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [blockVector_neg, Valuation.map_sub_swap] at hA1
    have hB := val_le_of_sub_le_of_le w (hA1.trans (hom 2 3)) hIndexJ
    have hA2 := approx_error_neg_le D w δ hA hTwoNe2 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact val_le_of_sub_le_of_le w (hA2.trans (hom 1 3)) hB
  have hkReal := (hScaleBound13 K F D u hu w δ q h2 hA hF (imported_bound_spec 3)).1
  have s1 : w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    val_triple_eq_transfer w ((imported_bound_spec 0).trans (imported_bound_spec 3).symm)
        ((imported_bound_spec 1).trans (imported_bound_spec 3).symm) h3 hkReal
      s0 (hom 2 3)
  have hValEq25 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = n746359 w u := fun i => imported_bound_spec _
  have hkBound6 := (hScaleBound13 K F D (u ∘ Equiv.swap 1 2) (stepCompatibility_of_hu hu _) w δ q h2 hA hF
    (by rw [hnA _ hValEq25]; exact hValEq25 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, e3] at hkBound6
  have s2 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (halfSymbol D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [approx_mul_identity, Valuation.map_neg]
      exact s0
    have h' := val_triple_eq_transfer w ((imported_bound_spec 0).trans (imported_bound_spec 3).symm)
        ((imported_bound_spec 2).trans (imported_bound_spec 3).symm)
      h3 hkBound6 hX (hom 1 3)
    rw [approx_mul_identity, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have hSumEstimate3 : w (halfSymbol D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := approx_error_sq_le D w δ hA hTwoNe2 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := approx_error_inv_le D w δ hA hTwoNe2 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have hEstimate13 := approx_error_inv_le D w δ hA hTwoNe2 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at hEstimate13
    have haLe : halfSymbol D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [halfSymbol, symbol]
    rw [haLe, sub_zero] at hEstimate13
    have valuation_second_log_deriv_diff_eq_one : w (halfSymbol D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      val_le_of_sub_le_of_le w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have b2 : w (halfSymbol D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := val_le_of_sub_le_of_le w (hEstimate13.trans (hom 0 3)) s1
    exact val_le_of_sub_le_of_le w (t1.trans (hom 2 0)) (Valuation.map_sub_le w valuation_second_log_deriv_diff_eq_one b2)
  unfold approxDefect
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => imported_bound_spec _]
  have hb : w (halfSymbol D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [hMDef] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans hSeventhPower2)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem val_combined_pow_seven_bound {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (hIndexJ : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have hJLeExp : J ≤ e := by
    by_contra hc
    push Not at hc
    have hElim2 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc hIndexJ) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have hNotConstant : J ≤ n := by rwa [max_eq_right hElim2.le] at hIndexJ
    have hLoc5 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hElim2 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right hLoc5.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ hLoc5 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have hUpper : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have hHX : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left hUpper]
    have hPowLe : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, hHX, ← hsq]
      exact pow_le_pow_left' (hNotConstant.trans hn) 2
    exact absurd hH (not_lt.2 hPowLe)
  refine ⟨hJLeExp, ?_⟩
  rwa [max_eq_left hJLeExp] at hH

theorem allPairSums_of_equal_val {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (hWitness : ∀ k, w (v k) = c) : n746359 w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (hWitness k).le
  · rw [← hWitness 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem blockVector_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (hWitness : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (logDeriv2 D (v i / v j)) ^ 7 := by
  unfold pp
  rw [allPairSums_of_equal_val w v c hWitness, map_mul, map_mul, map_pow, hWitness, hWitness,
    show c * c * w (logDeriv2 D (v i / v j)) ^ 7 = w (logDeriv2 D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem logDeriv_mul2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold logDeriv2
  rw [h]
  field_simp
  ring

theorem val_coord_eq_max_of_pairSums {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : AllPairSumsBelowMax w u) (k : Fin 4) : w (u k) = n746359 w u := by
  obtain ⟨hK6, -, hkReal⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u hK6) = n746359 w u := hkReal.symm
  have h2 := hO hK6 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem level_bound_of_compat_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (X : F)
    (hX : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u - X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) ^ 7 <
      max (f670928 D S.projectedUnitValuation u) (S.projectedUnitValuation X ^ 7) ^ 2)
    (hH : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) ^ 7 < f670928 D S.projectedUnitValuation u ^ 2) :
    stepCompatibility u S (X / logDeriv2 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, hDataZ, hO⟩ := hS
  have hN : ∀ k, S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := val_coord_eq_max_of_pairSums hO
  have hNBound : n746359 S.projectedUnitValuation u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.projectedUnitValuation).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.projectedUnitValuation u i j = S.projectedUnitValuation (logDeriv2 D (u i / u j)) ^ 7 :=
    blockVector_val_le D S.projectedUnitValuation u _ hN hNBound
  have hPairPowerFormula : ∀ (t : Fin 3) i j,
      pp D S.projectedUnitValuation (permutePairing t u) i j = S.projectedUnitValuation (logDeriv2 D
          (permutePairing t u i / permutePairing t u j)) ^ 7 :=
    fun t => blockVector_val_le D S.projectedUnitValuation (permutePairing t u) _ (fun k => hN _) hNBound
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i / u 3) - logDeriv2 D (u j / u 3) := by
    intro i j
    rw [← logDeriv_mul2 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have hPowUpper4 : logDeriv2 D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [logDeriv2]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 3))) (S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3))))
      (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, hPowUpper4]
  have hom : ∀ i j, S.projectedUnitValuation (logDeriv2 D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.projectedUnitValuation.map_sub _ _).trans (max_le (haM i) (haM j))
  have hMaxLePowSeven : f670928 D S.projectedUnitValuation u ≤ M ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.f670928
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have hRatioPowLeMax : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) ^ 7 ≤ f670928 D S.projectedUnitValuation u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) = M := by
    rcases le_total (max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 3))) (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))))
      (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.projectedUnitValuation (logDeriv2 D (u 0 / u 3))) (S.projectedUnitValuation (logDeriv2 D (u 1 /
        u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have hPowSevenLeMax : M ^ 7 ≤ f670928 D S.projectedUnitValuation u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact hRatioPowLeMax k
  have hMBound : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.projectedUnitValuation).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have hMNonneg3 : 0 < M := zero_lt_iff.2 hMBound
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3) =
      logDeriv2 D (u 0 / u 3) * (u 0 / u 3 + 1) + logDeriv2 D (u 1 / u 3) * (u 1 / u 3 + 1) +
        logDeriv2 D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, logDeriv2 D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.projectedUnitValuation (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 hNBound)).2 (hO k 3)
  have hPointwise : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.projectedUnitValuation (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) hMNonneg3
      _ = M := mul_one M
  have hSqrtBound2 : S.projectedUnitValuation (logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.projectedUnitValuation.map_add_lt (S.projectedUnitValuation.map_add_lt (hPointwise 0) (hPointwise 1)) (hPointwise 2)
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have h := S.small
    simpa using h
  have hTwoM2 : ∀ y, S.projectedUnitValuation y ≤ M → S.projectedUnitValuation (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation y ≤ S.projectedUnitValuation 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               hMNonneg3
      _ = M := one_mul M
  have hz : ∀ t, f670928 D S.projectedUnitValuation u ≤ o153732 D S.projectedUnitValuation (permutePairing t u) :=
      fun t => not_lt.1 fun h => hDataZ ⟨t, h⟩
  have key : ∀ y z : F, S.projectedUnitValuation y < M → S.projectedUnitValuation z < M →
      ¬ f670928 D S.projectedUnitValuation u ≤ max (S.projectedUnitValuation y ^ 7) (S.projectedUnitValuation z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (hPowSevenLeMax.trans_lt h7)
  have n0 : o153732 D S.projectedUnitValuation (permutePairing 0 u) =
      max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)) ^ 7) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [hPairPowerFormula, hPairPowerFormula]
    rfl
  have n1 : o153732 D S.projectedUnitValuation (permutePairing 1 u) =
      max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 2)) ^ 7) (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [hPairPowerFormula, hPairPowerFormula]
    rfl
  have hFirstBound4 : o153732 D S.projectedUnitValuation (permutePairing 2 u) =
      max (S.projectedUnitValuation (logDeriv2 D (u 0 / u 3)) ^ 7) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 1)) ^ 7) := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [hPairPowerFormula, hPairPowerFormula]
    rfl
  have hc' : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) = M := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne (haM 2) hNonzero
    refine key (logDeriv2 D (u 0 / u 1)) (logDeriv2 D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show logDeriv2 D (u 0 / u 1) = (logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) -
      2 * logDeriv2 D (u 1 / u 3) - logDeriv2 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt hSqrtBound2 (hTwoM2 _ (haM 1))) hlt
  have ha' : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) = M := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne (haM 1) hNonzero
    refine key (logDeriv2 D (u 0 / u 2)) (logDeriv2 D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show logDeriv2 D (u 0 / u 2) = (logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) -
      logDeriv2 D (u 1 / u 3) - 2 * logDeriv2 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt hSqrtBound2 hlt) (hTwoM2 _ (haM 2))
  have ha0 : S.projectedUnitValuation (logDeriv2 D (u 0 / u 3)) = M := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne (haM 0) hNonzero
    refine key (logDeriv2 D (u 0 / u 3)) (logDeriv2 D (u 2 / u 1)) hlt ?_ (hFirstBound4 ▸ hz 2)
    rw [show logDeriv2 D (u 2 / u 1) = (logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) -
      logDeriv2 D (u 0 / u 3) - 2 * logDeriv2 D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt hSqrtBound2 hlt) (hTwoM2 _ (haM 1))
  have hac : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) = M := by
    rw [show logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3) = -logDeriv2 D (u 0 / u 3) +
      (logDeriv2 D (u 0 / u 3) + logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) by ring,
      S.projectedUnitValuation.map_add_eq_of_lt_left, S.projectedUnitValuation.map_neg, ha0]
    rw [S.projectedUnitValuation.map_neg, ha0]
    exact hSqrtBound2
  have hP : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have hXSevenLower : S.projectedUnitValuation X ^ 7 ≤ f670928 D S.projectedUnitValuation u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.projectedUnitValuation X ^ 7) ^ 2 = (S.projectedUnitValuation X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have hHReal : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) < S.projectedUnitValuation X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.projectedUnitValuation X ^ 2) ^ 7 = (S.projectedUnitValuation X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) < S.projectedUnitValuation X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (hPowSevenLeMax.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.projectedUnitValuation (X ^ 2) < S.projectedUnitValuation X ^ 2 := by
      rw [show X ^ 2 = auxiliaryExpression D S.δ0 q0 u - (auxiliaryExpression D S.δ0 q0 u - X ^ 2 -
        logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) by ring]
      exact S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt hHReal hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (f670928 D S.projectedUnitValuation u) (S.projectedUnitValuation X ^ 7) ≤ M ^ 7 :=
      max_le hMaxLePowSeven (hXSevenLower.trans hMaxLePowSeven)
  have hPowSevenSq : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u - X ^ 2 - logDeriv2 D (u 1 / u 3) *
      logDeriv2 D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← hPowSevenSq]
    exact pow_le_pow_left₀ zero_le hmax 2
  have hEntropyLe : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← hPowSevenSq]
    exact pow_le_pow_left₀ zero_le hMaxLePowSeven 2
  have hY : S.projectedUnitValuation (X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) = auxiliaryExpression D S.δ0 q0 u -
      (auxiliaryExpression D S.δ0 q0 u - X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) -
      2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) by ring]
    refine S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt hEntropyLe hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos hMNonneg3 2) h2
  have hX2 : S.projectedUnitValuation X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.projectedUnitValuation.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have hwAux2 : S.projectedUnitValuation X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have hA7 : logDeriv2 D (u 1 / u 3) ≠ 0 := fun h => hMBound (by rw [← ha', h, map_zero])
  have hτ : S.projectedUnitValuation (X / logDeriv2 D (u 1 / u 3)) = 1 := by
    rw [map_div₀, hwAux2, ha', div_self hMBound]
  refine ⟨hA7, ?_, hτ, ?_⟩
  · rw [show logDeriv2 D (u 2 / u 3) - (X / logDeriv2 D (u 1 / u 3)) ^ 2 * logDeriv2 D (u 1 / u 3) =
      -(X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) / logDeriv2 D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ hMNonneg3).2 (by rw [← sq]; exact hY)
  · have e : (X / logDeriv2 D (u 1 / u 3) + 1) ^ 2 =
        (logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) / logDeriv2 D (u 1 / u 3) +
          ((X ^ 2 - logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3)) / logDeriv2 D (u 1 / u 3) ^ 2 +
            2 * (X / logDeriv2 D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.projectedUnitValuation ((logDeriv2 D (u 1 / u 3) + logDeriv2 D (u 2 / u 3)) / logDeriv2 D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self hMBound]
    have hsq : S.projectedUnitValuation ((X / logDeriv2 D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.projectedUnitValuation.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.projectedUnitValuation.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos hMNonneg3 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem exists_lex_repr {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      size2 a = r ∧ secondaryOrder a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [size2, ha]
  · simp [secondaryOrder, ha]

theorem lex_repr_mul (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem one_eq_lex_repr_zero :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem valuationOrder_one : secondaryOrder (1 : Γ) = 0 := by
  have h1 := one_eq_lex_repr_zero
  rw [h1]; simp [secondaryOrder]

theorem valuationOrder_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨r, n, rfl, -, hn⟩ := exists_lex_repr ha
  obtain ⟨s, m, rfl, -, hm⟩ := exists_lex_repr hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [secondaryOrder, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem valuationOrder_pow {a : Γ} (ha : a ≠ 0) (k : ℕ) : secondaryOrder (a ^ k) = k * secondaryOrder a := by
  induction k with
  | zero => rw [pow_zero, valuationOrder_one]; simp
  | succ k ih =>
    rw [pow_succ, valuationOrder_mul (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem valuationOrder_max_one (x : Γ) (hx : size2 x = 0) : secondaryOrder (max 1 x) = min 0 (secondaryOrder x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, valuationOrder_one]; simp [secondaryOrder]
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_repr h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := one_eq_lex_repr_zero
  rw [hn]
  rcases le_or_gt n 0 with hnNonneg | hnNonneg
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hnNonneg⟩
    rw [max_eq_left this, valuationOrder_one]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hnNonneg.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem dim_lt_of_lt_order_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : secondaryOrder a = 0) (hNonneg6 : secondaryOrder b = 0)
    (h : a < b) : size2 a < size2 b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_repr ha
  obtain ⟨s, m, rfl, hs, hm⟩ := exists_lex_repr hb
  rw [lex_repr_mul] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem lt_of_dim_lt6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := exists_lex_repr ha
  obtain ⟨s, m, rfl, hs, hm⟩ := exists_lex_repr hb
  rw [lex_repr_mul]; left; rwa [← hr, ← hs]

theorem dim_one5 : size2 (1 : Γ) = 0 := by
  have h1 := one_eq_lex_repr_zero
  rw [h1]; simp [size2]

theorem logDeriv_div6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem squareStep_spec {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {x y : F} (h : S.projectedUnitValuation (x -
        y) < S.projectedUnitValuation y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := dim_lt_of_lt_order_zero ((S.projectedUnitValuation.ne_zero_iff).mpr hxy) ((S.projectedUnitValuation.ne_zero_iff).mpr hy)
    (S.real2 _) (S.real2 _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := lt_of_dim_lt6 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem val_mul_lt_bound {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem coord_bound_of_step_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir) :
    secondaryOrder (f670928 D (S.w d) u) = 7 * (secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) + 2 *
        min 0 (secondaryOrder (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hNonneg, hCA, hτ1, hTauRel⟩ := hτ
  have hNonzero := hu.ne
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.projectedUnitValuation (u j) = n746359 S.projectedUnitValuation u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
    have hk' : n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply squareStep_spec
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have hNBound2 : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hNonzero 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => logDeriv2 D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, logDeriv2 D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact logDeriv_div6 D (hNonzero i) (hNonzero j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [logDeriv2]; field_simp [hNonzero i]
  rw [hom] at hNonneg hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with hADef
  set B := E 0 - E 3 with hBDef
  set C := E 2 - E 3 with hCEq
  set α := S.projectedUnitValuation A with hα
  have hα0 : α ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr hNonneg
  have hAlphaNonzero : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have hNz : S.projectedUnitValuation (u 3) ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr (hNonzero 3)
  have hQ : S.projectedUnitValuation (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.projectedUnitValuation ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, hTauRel, one_pow, one_mul]
  have hTauMem12 : S.projectedUnitValuation (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.projectedUnitValuation C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.projectedUnitValuation B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.projectedUnitValuation (u 0 * B) ≤ S.projectedUnitValuation (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hNz)).mp e2
  have hXSqBound : ∀ x : F, S.projectedUnitValuation x ≤ α → S.projectedUnitValuation (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation x ≤ S.projectedUnitValuation 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left hAlphaNonzero h2
  have hOff2 : ∀ i x, S.projectedUnitValuation x ≤ α → S.projectedUnitValuation ((u i + u 3) * x) <
      S.projectedUnitValuation (u 3) * α := fun i x hx =>
    val_mul_lt_bound _ (by rw [hN 3]; exact hO i 3) hx hα0
  have hSumLtAlpha : S.projectedUnitValuation (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.projectedUnitValuation (u 3 * (B + A + C)) < S.projectedUnitValuation (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hOff2 0 B hB) (hOff2 1 A le_rfl))
        (hOff2 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr hNz)).mp e2
  have reduced_theta_diff_mem_constants : S.w d C = S.w d (τ ^ 2 * A) := by
    apply squareStep_spec; rw [hQ]; exact hCA
  have baseSpan_pow_le_heightBound : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply squareStep_spec
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact hSumLtAlpha
    · rw [Valuation.map_neg]; exact hXSqBound _ hTauMem12.le
  have hValSubAC : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply squareStep_spec
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact hXSqBound _ hTauMem12.le
    · rw [Valuation.map_neg]; exact hXSqBound _ hQ.le
  have hValSubBA : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply squareStep_spec
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (hXSqBound _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact hSumLtAlpha
  have hValSubBC : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply squareStep_spec
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (hXSqBound _ hC.le)
    rw [Valuation.map_neg]; exact hSumLtAlpha
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have lower_bound_ack_iterate : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have modifiedWeights : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have hDiffZeroOne : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [hBDef, hADef]; ring, hValSubBA]; exact bQ
  have hDiffValEq : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [hBDef, hCEq]; ring, hValSubBC]; exact lower_bound_ack_iterate
  have hEqImp : S.w d (E 0 - E 3) ≤ T := baseSpan_pow_le_heightBound.le.trans modifiedWeights
  have hWeightLe4 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [hADef, hCEq]; ring, hValSubAC]; exact modifiedWeights
  have hDiffOneThreeBound : S.w d (E 1 - E 3) ≤ T := lower_bound_ack_iterate
  have hDiffThree : S.w d (E 2 - E 3) ≤ T := reduced_theta_diff_mem_constants.le.trans bQ
  have hQPowBound2 : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hDiffZeroOne
  have hBlockZeroEstimate : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hDiffValEq
  have hDiffLast : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hEqImp
  have hBlockOneEstimate : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hWeightLe4
  have hDiffLastOne : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hDiffOneThreeBound
  have hAlg32 : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact hDiffThree
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact hDiffZeroOne | exact hDiffValEq | exact hEqImp | exact hQPowBound2 | exact hWeightLe4 | exact hDiffOneThreeBound
      | exact hBlockZeroEstimate | exact hBlockOneEstimate | exact hDiffThree | exact hDiffLast | exact hDiffLastOne | exact hAlg32
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * logDeriv2 D (u i / u j) ^ 7) / n746359 (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, hNBound2, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : ArithmeticCore.DiophantineExamples.f670928 D (S.w d) u = T ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have hETBound : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [hETBound, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have hETBound : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, reduced_theta_diff_mem_constants, map_mul, map_pow]
        rw [hETBound, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have hMBound : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have hValANeZero : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr hNonneg
  have hT0 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hMBound) hValANeZero
  have hlg : size2 (S.w d τ) = 0 := by rw [S.size d τ, hτ1, dim_one5]
  rw [hep, valuationOrder_pow hT0 7, hT, valuationOrder_mul (pow_ne_zero 2 hMBound) hValANeZero,
    valuationOrder_pow hMBound 2, hM, valuationOrder_max_one _ hlg]
  push_cast
  ring

theorem exists_repr_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem dim_lex_repr (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [size2]

theorem valuationOrder_lex_repr (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [secondaryOrder]

theorem lex_repr_mul_lex_repr (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem valuationOrder_mul_of_ne {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : secondaryOrder (γ * η) = secondaryOrder γ + secondaryOrder η := by
  obtain ⟨r, n, rfl⟩ := exists_repr_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_repr_of_ne_zero hη
  rw [lex_repr_mul_lex_repr, valuationOrder_lex_repr, valuationOrder_lex_repr, valuationOrder_lex_repr]
  ring

theorem dim_mul_of_ne {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : size2 (γ * η) = size2 γ + size2 η := by
  obtain ⟨r, n, rfl⟩ := exists_repr_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_repr_of_ne_zero hη
  rw [lex_repr_mul_lex_repr, dim_lex_repr, dim_lex_repr, dim_lex_repr]

theorem le_iff_order_ge_of_dim_eq3 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : size2 γ = size2 η) :
    γ ≤ η ↔ secondaryOrder η ≤ secondaryOrder γ := by
  obtain ⟨r, n, rfl⟩ := exists_repr_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_repr_of_ne_zero hη
  rw [dim_lex_repr, dim_lex_repr] at h
  subst h
  rw [valuationOrder_lex_repr, valuationOrder_lex_repr, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem lt_of_dim_lt_right_ne {γ η : Γ} (hη : η ≠ 0) (h : size2 γ < size2 η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := exists_repr_of_ne_zero hγ
  obtain ⟨r', n', rfl⟩ := exists_repr_of_ne_zero hη
  rw [dim_lex_repr, dim_lex_repr] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem dim_and_order_one5 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, dim_lex_repr, valuationOrder_lex_repr]
  simp

theorem dim_le_of_le10 {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : size2 γ ≤ size2 η := by
  by_contra hlt
  exact absurd h (not_le.mpr (lt_of_dim_lt_right_ne hγ (lt_of_not_ge hlt)))

theorem dim_inv3 {γ : Γ} (h : γ ≠ 0) : size2 γ⁻¹ = -size2 γ := by
  have e := dim_mul_of_ne h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, dim_and_order_one5.1] at e
  linarith

theorem valuationOrder_pow_of_ne {γ : Γ} (h : γ ≠ 0) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero => simp [dim_and_order_one5.2]
  | succ n ih =>
    rw [pow_succ, valuationOrder_mul_of_ne (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem dim_max3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (max a b) = max (size2 a) (size2 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le10 ha h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le10 hb h)]


def sameDim (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ size2 a = size2 b

theorem sameDim_mul {a a' b b' : Γ} (ha : sameDim a a')
    (hb : sameDim b b') : sameDim (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [sameDim, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [sameDim, h1, e]
  have hAtZero : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have hFirst : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, hAtZero, hFirst], ?_⟩
  rw [dim_mul_of_ne h0 h1, dim_mul_of_ne hAtZero hFirst, ha.2, hb.2]

theorem sameDim_inv {a a' : Γ} (ha : sameDim a a') :
    sameDim a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [sameDim, h0, e]
  have hAtZero : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, hAtZero], ?_⟩
  rw [dim_inv3 h0, dim_inv3 hAtZero, ha.2]

theorem sameDim_div {a a' b b' : Γ} (ha : sameDim a a')
    (hb : sameDim b b') : sameDim (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact sameDim_mul ha (sameDim_inv hb)

theorem sameDim_pow {a a' : Γ} (ha : sameDim a a') (n : ℕ) :
    sameDim (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact sameDim_mul ih ha

theorem sameDim_max {a a' b b' : Γ} (ha : sameDim a a')
    (hb : sameDim b b') : sameDim (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have hAtZero : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have hFirst : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hAtZero) (le_max_left _ _))
  · rw [dim_max3 h0 h1, dim_max3 hAtZero hFirst, ha.2, hb.2]

theorem sameDim_finset_sup {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, sameDim (f i) (g i)) : sameDim (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact sameDim_max (h i) ih

theorem squareStep_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : sameDim (S.w d g) (S.projectedUnitValuation g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem squareStep_shift_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    sameDim (n746359 (S.w d) v) (n746359 S.projectedUnitValuation v) :=
  sameDim_finset_sup _ _ _ fun i => squareStep_weight_bound S d (v i)

theorem squareStep_level_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    sameDim (f670928 D (S.w d) v) (f670928 D S.projectedUnitValuation v) :=
  sameDim_finset_sup _ _ _ fun _ =>
    sameDim_div (squareStep_weight_bound S d _)
      (sameDim_pow (squareStep_shift_bound S d v) 2)

theorem squareStep_dir_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    sameDim (normalizedRankWeight D (S.w d) δ v)
      (S.projectedUnitValuation ((∏ i, v i) * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 S.projectedUnitValuation v ^ 4) :=
  sameDim_div (squareStep_weight_bound S d _)
    (sameDim_pow (squareStep_shift_bound S d v) 4)

theorem sameDim_le_transfer {a a0 b prodB : Γ} (ha : sameDim a a0)
    (hb : sameDim b prodB) (hba : prodB ≤ a0) (ha0 : a0 ≠ 0) :
    secondaryOrder (max a b ^ 14) ≤ 14 * secondaryOrder a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, valuationOrder_pow_of_ne ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have hNonneg6 : prodB ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : size2 b ≤ size2 a := by
      rw [hb.2, ha.2]
      exact dim_le_of_le10 hNonneg6 hba
    have h2 : size2 a ≤ size2 b := dim_le_of_le10 ha' h
    have h3 := (le_iff_order_ge_of_dim_eq3 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, valuationOrder_pow_of_ne hb']
    push_cast
    omega


theorem approx_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ' g h) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) := by
  have hTwoNe2 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : halfSymbol D δ' g h = halfSymbol D δ g h + ((δ' g - δ g - φ * D g) / g * logDeriv2 D h -
      (δ' h - δ h - φ * D h) / h * logDeriv2 D g) / 2 := by
    simp only [halfSymbol, symbol, logDeriv2]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * logDeriv2 D h -
      (δ' h - δ h - φ * D h) / h * logDeriv2 D g) / 2) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem mul_div_pow_four_le {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem mul_pow_seven_div_mono {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem maxVal_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem approx_error_combined {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : normalizedRankWeight D w δ (u ∘ σ) ≤ f670928 D w u) :
    w ((∏ i, (u ∘ σ) i) * halfSymbol D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      n746359 w (u ∘ σ) ^ 4 ≤ f670928 D w u := by
  set v := u ∘ σ with hWitness
  have hNz2 : ∀ i, v i ≠ 0 := fun i => hNonzero (σ i)
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : n746359 w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNz2 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w u := fun i j => by
    show w (v i * v j * logDeriv2 D (v i / v j) ^ 7) / n746359 w v ^ 2 ≤ _
    rw [hWitness, maxVal_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have hJ3 := approx_error_bound D w δ δ' φ h2 hc (div_ne_zero (hNz2 1) (hNz2 3))
    (div_ne_zero (hNz2 2) (hNz2 3))
  have hom : ∀ i, w (∏ i, v i) * w (logDeriv2 D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (logDeriv2 D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ f670928 D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 hJ3 with h | h
  · refine le_trans (mul_pow_seven_div_mono h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (mul_pow_seven_div_mono h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := mul_div_pow_four_le (hle 0) (hle 2) hN
  · refine le_trans (mul_pow_seven_div_mono h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (logDeriv2 D (v 2 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (logDeriv2 D (v 2 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := mul_div_pow_four_le (hle 0) (hle 1) hN

theorem blockVector_val_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem order_bound_of_step_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤
        f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : ¬ HasSubmaximalPairing D (S.w d) u) :
    directionalRadiusOrder u S d ≤ 14 * secondaryOrder (f670928 D (S.w d) u) := by
  have hu : NondegenerateSolution D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 hTwoNe2
  have hc : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    simpa using hφ g
  show secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) ≤ _
  rw [ArithmeticCore.DiophantineExamples.pairingGrowth, dif_neg hd]
  refine sameDim_le_transfer (squareStep_level_le S d u)
    (sameDim_finset_sup _ _ _ fun k => squareStep_dir_bound S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => approx_error_combined D S.projectedUnitValuation S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ hIndexJ)) (blockVector_val_le_max D S.projectedUnitValuation u hu)
  exact Finset.le_sup (f := fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace Aux7

theorem lt_of_dim_lt_of_ne {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem dim_lt_of_lt_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hlt : γ < γ') : size2 γ < size2 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem dim_mul_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem squareStep_val_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y z : F} (h : S.projectedUnitValuation x <
        S.projectedUnitValuation y) (hz : z ≠ 0)
    (hZero : size2 (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have hyStep : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have hZAux2 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply lt_of_dim_lt_of_ne ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero hyStep hZAux2)
    rw [map_mul, dim_mul_ne_zero hyStep hZAux2, hZero, add_zero, S.size, S.size]
    exact dim_lt_of_lt_order_eq ((S.projectedUnitValuation).ne_zero_iff.mpr hx) ((S.projectedUnitValuation).ne_zero_iff.mpr hy)
      (by rw [S.real2, S.real2]) h

theorem lt_one_iff_dim_order3 (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ size2 γ < 0 ∨ (size2 γ = 0 ∧ 0 < secondaryOrder γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem compat_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} (hO : AllPairSumsBelowMax S.projectedUnitValuation u) (i : Fin 4) :
    S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.projectedUnitValuation (u k))
  have hm' : n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.projectedUnitValuation (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.projectedUnitValuation (u i) < S.projectedUnitValuation (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.projectedUnitValuation.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem compat_charZero_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} (hu : NondegenerateSolution D u)
        (hO : AllPairSumsBelowMax S.projectedUnitValuation u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ size2 (S.projectedUnitValuation ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have hNonzero : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨hNonzero, ?_⟩
  have hk : 0 < S.projectedUnitValuation (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.projectedUnitValuation ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, compat_val_bound hO k]
    exact hO i j
  rcases (lt_one_iff_dim_order3 _ ((Valuation.ne_zero_iff _).mpr hNonzero)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.real2]; exact lt_irrefl 0)

theorem pair_sum_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ size2 (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨hNonzero, hlg⟩ := compat_charZero_bound hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (lt_one_iff_dim_order3 _ ((Valuation.ne_zero_iff _).mpr hNonzero)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (compat_charZero_bound hu hO i j 3).2

theorem dim_coe10 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem dim_mul11 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, dim_coe10, dim_coe10, dim_coe10,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem dim_pow6 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, dim_coe10]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul11 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem dim_le_of_le_both_ne {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    size2 a ≤ size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [dim_coe10, dim_coe10]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem logDeriv_mul_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem deriv_val_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (logDeriv2 D x) := by
  unfold logDeriv2
  rw [map_div₀, h1, div_one]

theorem coords_val_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
  have hn : n746359 w u = c := by
    unfold n746359
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem level_contradiction_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) :
    f670928 D S.projectedUnitValuation u = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 ∧ ∀ d, f670928 D (S.w d) u ≠ 0 ∧
      size2 (f670928 D (S.w d) u) = 7 * size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, hiBound3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
  have hPivotNeZero : n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u i0) := by
    unfold n746359
    exact hiBound3
  have hw : ∀ i, S.projectedUnitValuation (u i) = S.projectedUnitValuation (u i0) := by
    intro i
    have hlt : S.projectedUnitValuation (u i + u i0) < S.projectedUnitValuation (-u i0) := by
      rw [Valuation.map_neg, ← hPivotNeZero]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.projectedUnitValuation (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (hNonzero i0)
  have hq : ∀ i, S.projectedUnitValuation (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have hProdNe4 := coords_val_bound D S.projectedUnitValuation u h0 hw
  have hom : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i / u 3) - logDeriv2 D (u j / u 3) := by
    intro i j
    rw [← logDeriv_mul_inv D (div_ne_zero (hNonzero i) (hNonzero 3)) (div_ne_zero (hNonzero j) (hNonzero 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (hNonzero 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have hPowAux4 : S.projectedUnitValuation (τ ^ 2 * logDeriv2 D (u 1 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have e : logDeriv2 D (u 2 / u 3) =
        τ ^ 2 * logDeriv2 D (u 1 / u 3) + (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [hPowAux4]), hPowAux4]
  have h3 : logDeriv2 D (u 3 / u 3) = 0 := by
    rw [div_self (hNonzero 3)]
    unfold logDeriv2
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have hTLe := hNonzero 3
    field_simp
    linear_combination e
  have hw0 : S.projectedUnitValuation (logDeriv2 D (u 0 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have hDEq2 : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← deriv_val_bound D S.projectedUnitValuation (hq 0), hsum, hDEq2]
    calc S.projectedUnitValuation (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.projectedUnitValuation (-D (u 1 / u 3))) (S.projectedUnitValuation (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
        rw [Valuation.map_neg, deriv_val_bound D S.projectedUnitValuation (hq 1),
          deriv_val_bound D S.projectedUnitValuation (hq 2), hc, max_self]
  have hk : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.projectedUnitValuation (logDeriv2 D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.projectedUnitValuation (logDeriv2 D (u i / u j)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have hPos10 : f670928 D S.projectedUnitValuation u = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    unfold f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.projectedUnitValuation u c.1 c.2 ≤ _
        rw [hProdNe4]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← hProdNe4 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨hPos10, fun d => ?_⟩
  have hThree2 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (hNonzero 3)
  have hWitness : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (pair_sum_bound_closed hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hThree2] at e
    exact e
  have hPpEq := coords_val_bound D (S.w d) u hThree2 hWitness
  have hValBlockNeZero : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (logDeriv2 D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
    rw [← hPpEq 1 3]
    unfold f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hValBlockPowNeZero : S.w d (logDeriv2 D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 hValBlockNeZero
  have hMaxNeZero : f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hValBlockPowNeZero) hle)
  refine ⟨hMaxNeZero, ?_⟩
  obtain ⟨c, -, hcAux⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have hFEq8 : f670928 D (S.w d) u = S.w d (logDeriv2 D (u c.1 / u c.2)) ^ 7 := by
    rw [← hPpEq]
    exact hcAux
  have hValueNeZero4 : S.w d (logDeriv2 D (u c.1 / u c.2)) ≠ 0 := fun h =>
    hMaxNeZero (by rw [hFEq8, h, zero_pow (by norm_num)])
  have hm0 : S.projectedUnitValuation (logDeriv2 D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp hValueNeZero4)
  have haZero : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : size2 (S.w d (logDeriv2 D (u c.1 / u c.2))) ≤ size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact dim_le_of_le_both_ne hm0 haZero (hb _ _)
  have h2 : size2 (S.w d (logDeriv2 D (u 1 / u 3)) ^ 7) ≤ size2 (S.w d (logDeriv2 D (u c.1 / u c.2)) ^ 7) := by
    rw [← hFEq8]
    exact dim_le_of_le_both_ne hValBlockPowNeZero hMaxNeZero hle
  rw [dim_pow6 hValBlockNeZero, dim_pow6 hValueNeZero4] at h2
  rw [hFEq8, dim_pow6 hValueNeZero4]
  push_cast at h2 ⊢
  linarith

theorem dim_coe_eq_fst (a : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [size2]

theorem dim_mul_nonzero3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, dim_coe_eq_fst, dim_coe_eq_fst, dim_coe_eq_fst,
    toAdd_mul]
  rfl

theorem dim_div5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x / y) = size2 x - size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, dim_coe_eq_fst, dim_coe_eq_fst, dim_coe_eq_fst,
    toAdd_div]
  rfl

theorem dim_pow_any (x : Γ) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, dim_coe_eq_fst]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [size2]
    · rw [pow_succ, dim_mul_nonzero3 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem dim_mono4 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe_eq_fst, dim_coe_eq_fst]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem dim_max_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_mono4 hx h)]
  · rw [max_eq_left h, max_eq_left (dim_mono4 hy h)]

theorem dimPair_mul {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ size2 (max x y) = size2 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 hAtZero) (le_max_left _ _)).ne'
  · rw [dim_max_nonzero h0 h1, dim_max_nonzero hAtZero hFirst, hx.2, hy.2]

theorem dimPair_finset_prod {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ size2 (f i) = size2 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ size2 (s.sup f) = size2 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact dimPair_mul (h a) ih

theorem dimPair_div {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ size2 (x * y) = size2 (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero hAtZero hFirst), ?_⟩
  rw [dim_mul_nonzero3 h0 h1, dim_mul_nonzero3 hAtZero hFirst, hx.2, hy.2]

theorem dimPair_max {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ size2 (x / y) = size2 (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero hAtZero hFirst), ?_⟩
  rw [dim_div5 h0 h1, dim_div5 hAtZero hFirst, hx.2, hy.2]

theorem dimPair_pow {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ size2 (x ^ n) = size2 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact dimPair_div ih hx

theorem squareStep_level_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (f670928 D (S.w d) u = 0 ↔ f670928 D S.projectedUnitValuation u = 0) ∧ size2 (f670928 D (S.w d) u) =
        size2 (f670928 D S.projectedUnitValuation u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.projectedUnitValuation g = 0) ∧ size2 (S.w d g) = size2 (S.projectedUnitValuation g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (n746359 (S.w d) u = 0 ↔ n746359 S.projectedUnitValuation u = 0) ∧ size2 (n746359 (S.w d) u) =
      size2 (n746359 S.projectedUnitValuation u) :=
    dimPair_finset_prod _ _ _ fun i => hw (u i)
  unfold ArithmeticCore.DiophantineExamples.f670928 ArithmeticCore.DiophantineExamples.pp
  exact dimPair_finset_prod _ _ _ fun c =>
    dimPair_max (hw _) (dimPair_pow hA 2)

theorem weight_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir) :
    size2 (pairingGrowth D (S.w d) (S.δ d) u) = 14 * size2 (f670928 D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, hDataZ, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : pairingGrowth D S.projectedUnitValuation S.δ0 u = f670928 D S.projectedUnitValuation u ^ 14 := by
    unfold ArithmeticCore.DiophantineExamples.pairingGrowth
    rw [dite_cond_eq_false (eq_false hDataZ)]
    show max (f670928 D S.projectedUnitValuation u) (approxDefect D S.projectedUnitValuation S.δ0 u) ^ 14 = _
    rw [max_eq_left hIndexJ]
  rw [h1, h0, dim_pow_any, (squareStep_level_nonneg S u d).2]
  push_cast
  ring

theorem lt_one_of_dim_neg5 {γ : Γ} (h : size2 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold size2 at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem dim_neg_of_lt_one_order_zero2 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : secondaryOrder γ = 0) : size2 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold size2
  unfold secondaryOrder at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem shift_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 0 u) < f670928 D (S.w d) u) :
    f670928 D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      pairingGrowth D (S.w d) (S.δ d) u := by
  have hNonzero : ∀ i, u i ≠ 0 := hS.2.1.ne
  have hFine : permutePairing 0 u = u := by
    funext i
    simp [permutePairing]
  rw [hFine] at hd
  have hw0 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply lt_one_of_dim_neg5
    rw [S.size]
    have hPow20 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact dim_neg_of_lt_one_order_zero2 ((_root_.map_ne_zero _).mpr hPow20) hw0 (S.real2 2)
  have hSum7 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [hSum7.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (hNonzero 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (pair_sum_bound_closed hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : ArithmeticCore.ValuationComplexes.n746359 (S.w d) u = S.w d (u 1) := by
    unfold ArithmeticCore.ValuationComplexes.n746359
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have hFourK : ArithmeticCore.ValuationComplexes.pairMaxRatio (S.w d) u = 1 := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    lt_one_of_dim_neg5 (pair_sum_bound_closed hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (hNonzero 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hNonzero 3))) hlt
  have hApprox4 : ArithmeticCore.DiophantineExamples.LocalConfiguration D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    rw [if_pos hApprox4]
    have e : (∏ i, u i) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol
      rw [Fin.prod_univ_four]
      field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (pair_sum_bound_closed hS d 0 1).1,
      (pair_sum_bound_closed hS d 2 1).1, (pair_sum_bound_closed hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  rw [hFourK, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem dim_order_coe3 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [size2, secondaryOrder]

theorem dim_order_mul7 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a * b) = size2 a + size2 b ∧ secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [dim_order_coe3, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem dim_order_one7 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have h := dim_order_coe3 1
  simpa using h

theorem dim_order_pow3 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    size2 (a ^ n) = n * size2 a ∧ secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simpa using dim_order_one7
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := dim_order_mul7 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem eq_of_dim_order_eq5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b)
    (h2 : secondaryOrder a = secondaryOrder b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(dim_order_coe3 x).1, (dim_order_coe3 y).1] at h1
  rw [(dim_order_coe3 x).2, (dim_order_coe3 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem dir_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 0 u) < f670928 D (S.w d) u)
    (hF : secondaryOrder (f670928 D (S.w d) u) = 7 * (secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) + 2 *
        min 0 (secondaryOrder (S.w d τ)))) :
    0 < secondaryOrder (S.w d τ) := by
  by_contra hNegReal
  have hneg := not_lt.mp hNegReal
  have hu : NondegenerateSolution D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have hTauNonneg : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have hDimTauZero : size2 (S.w d τ) = 0 := by rw [S.size, hτ1]; exact dim_order_one7.1
  have hDiffAt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hTauNonneg
  have hyStep : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have hZero : size2 (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (dim_order_pow3 hDiffAt 2).1, hDimTauZero, mul_zero]
  have hA := squareStep_val_identity S d hlt (pow_ne_zero 2 hTauNonneg) hZero
  have hc : S.w d (logDeriv2 D (u 2 / u 3)) = S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : logDeriv2 D (u 2 / u 3) =
        (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) + logDeriv2 D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero hyStep (pow_ne_zero 2 hDiffAt)
  obtain ⟨-, hC⟩ := level_contradiction_closed hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨hENonneg, hCOrder2⟩ := hC d
  have hMin2 : min 0 (secondaryOrder (S.w d τ)) = secondaryOrder (S.w d τ) := min_eq_right hneg
  rw [hMin2] at hF
  have hE : f670928 D (S.w d) u = S.w d (logDeriv2 D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply eq_of_dim_order_eq5 hENonneg (pow_ne_zero 7 hc0)
    · rw [hCOrder2, (dim_order_pow3 hc0 7).1, (dim_order_mul7 hyStep (pow_ne_zero 2 hDiffAt)).1,
        (dim_order_pow3 hDiffAt 2).1, hDimTauZero]
      push_cast
      ring
    · rw [hF, (dim_order_pow3 hc0 7).2, (dim_order_mul7 hyStep (pow_ne_zero 2 hDiffAt)).2,
        (dim_order_pow3 hDiffAt 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (pair_sum_bound_closed hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = f670928 D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have hFine : permutePairing 0 u = u := by
    funext i
    simp [permutePairing]
  rw [hFine] at hd
  have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem approx_error_sub_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hBridge : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (halfSymbol D δ' g h - halfSymbol D δ g h) ≤ max (w (logDeriv2 D g)) (w (logDeriv2 D h)) := by
  have key : halfSymbol D δ' g h - halfSymbol D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * logDeriv2 D h - (δ' h - δ h - φ * D h) / (2 * h) * logDeriv2 D g := by
    simp only [halfSymbol, symbol, logDeriv2]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right hBridge zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem approx_sub_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ (-g) (-h) = halfSymbol D (fun x => -δ (-x)) g h := by
  simp only [halfSymbol, symbol, map_neg, neg_mul_neg]
  ring

theorem pathApprox_neg_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem compat_coord_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {τ : F} (hτ : stepCompatibility u S τ) :
    S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
  have e : logDeriv2 D (u 2 / u 3) =
      (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) + τ ^ 2 * logDeriv2 D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem val_coord_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : AllPairSumsBelowMax w u) (j : Fin 4) : w (u j) = n746359 w u := by
  obtain ⟨i0, -, hiBound3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : n746359 w u = w (u i0) := hiBound3
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem encoded_level_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) :
    S.projectedUnitValuation (halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ∧
      ∀ d, S.projectedUnitValuation (halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation
          (logDeriv2 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have hTwoPow3 : S.projectedUnitValuation ((2 : ℕ) : F) = S.projectedUnitValuation 2 := by norm_num
  have hba := compat_coord_bound hτ
  have hnA := val_coord_le_max S.projectedUnitValuation u hO
  have hjk : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    have h1 : normalizedRankWeight D S.projectedUnitValuation S.δ0 u ≤ approxDefect D S.projectedUnitValuation S.δ0 u := by
      unfold approxDefect
      have := Finset.le_sup (f := fun k : Fin 4 => normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans hIndexJ
    rw [(level_contradiction_closed hS hτ).1] at h3
    have hn : n746359 S.projectedUnitValuation u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : normalizedRankWeight D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 /
        u 3) (u 2 / u 3)) ^ 7 := by
      unfold normalizedRankWeight
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show n746359 S.projectedUnitValuation u * n746359 S.projectedUnitValuation u *
            n746359 S.projectedUnitValuation u * n746359 S.projectedUnitValuation u =
            n746359 S.projectedUnitValuation u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) =
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := max_eq_left hba
  have hNonneg : S.projectedUnitValuation (halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    rw [neg_div, neg_div, approx_sub_identity]
    have hd := approx_error_sub_le D S.projectedUnitValuation S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := pathApprox_neg_bound S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection (u 1 / u 3); simpa using this)
      (by have := pathApprox_neg_bound S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : halfSymbol D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (halfSymbol D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨hNonneg, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := approx_error_sub_le D S.projectedUnitValuation S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← hTwoPow3]; exact hφ _) (by rw [← hTwoPow3]; exact hφ _)
  have hom : ∀ i, logDeriv2 D (-u i / u 3) = logDeriv2 D (u i / u 3) := by
    intro i
    simp only [logDeriv2, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd hNonneg)


theorem step_val_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hA : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) ^ 7 < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 14)
    (hj : S.projectedUnitValuation (halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3))) (d : S.Dir) :
    S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, hDiff, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 hDiff d _ _ hg hg'
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := by
    intro x
    simp only [logDeriv2, map_neg, neg_div_neg_eq]
  set A := S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) with hADef
  have hNonneg : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have hAPos : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr hNonneg) 2
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTauZero : S.projectedUnitValuation (τ ^ 2 * logDeriv2 D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) = A := by
    rw [← hTauZero]
    exact Valuation.map_eq_of_sub_lt _ (by rw [hTauZero]; exact hτ.2.1)
  have hsize : size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤
        S.projectedUnitValuation 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left hAPos h2
  have hA2 : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) < A ^ 2 := by
    by_contra hCompatibility
    have hcon := not_lt.mp hCompatibility
    have h7 : A ^ 14 ≤ S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : auxiliaryExpression D (S.δ d) (q d) u =
      (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) + auxiliaryExpression D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem lt_one_of_dim_neg_ne (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem lt_one_of_order_pos (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem eq_of_sq_eq3 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem square_step_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir)
    (hDiffAt : 0 < secondaryOrder (S.w d τ)) (hH : S.projectedUnitValuation (auxiliaryExpression D (S.δ d)
        (q d) u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2)
    (hj : S.projectedUnitValuation (halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * logDeriv2 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hEstimates := hS.1.1.2.1
  have hDiff := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have huSumZero : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hhAux : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination huSumZero
  have hOneAddEq : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [hhAux, neg_div]
    ring
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := by
    intro x
    simp only [logDeriv2, map_neg, neg_div_neg_eq]
  have hTauNonneg : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hZero : size2 (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [size2]
    rfl
  have hDerivAux10 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * logDeriv2 D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [hhAux, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, logDeriv2]
    field_simp
  set v := S.w d with hWitness
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with hgDef
  set h := (u 0 + u 1) / u 3 with hDef2
  set a := logDeriv2 D (u 1 / u 3) with hA6
  set c := logDeriv2 D (u 2 / u 3) with hcEq
  have hga : logDeriv2 D g = a := by rw [hgDef, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hhNonneg2 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have hValANonzero : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hBaseBlockNeZero : S.projectedUnitValuation a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hvTauNeZero : v τ ≠ 0 := (_root_.map_ne_zero _).mpr hTauNonneg
  have tr : ∀ x : F, S.projectedUnitValuation x < S.projectedUnitValuation (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => squareStep_val_identity S d hx (pow_ne_zero 2 hTauNonneg) hZero
  have hwTwoLtOne : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoVal : v 2 < 1 := by
    have := squareStep_val_identity S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact hwTwoLtOne)
      one_ne_zero (by rw [map_one]; simp [size2]; rfl)
    rwa [mul_one, map_one] at this
  have hLe01B := (pair_sum_bound_closed hS d 0 1).2
  have hLastPair : v (u 2 / u 3) = 1 := (pair_sum_bound_closed hS d 2 3).1
  have hValH : v h < 1 := lt_one_of_dim_neg_ne _ ((_root_.map_ne_zero _).mpr hhNonneg2) hLe01B
  have hHtBound : S.projectedUnitValuation h < 1 := lt_one_of_dim_neg_ne _ ((_root_.map_ne_zero _).mpr hhNonneg2)
    (by rw [← S.size d]; exact hLe01B)
  have hvOneAddH : v (1 + h) = 1 := by rw [hOneAddEq, neg_div, Valuation.map_neg, hLastPair]
  have hvTauAux : v τ < 1 :=
    lt_one_of_order_pos _ hvTauNeZero (by rw [hWitness, S.size, hτ.2.2.1]; simp [size2]; rfl) hDiffAt
  have hlt := squareStep_val_identity S d hτ.2.1 (pow_ne_zero 2 hTauNonneg) hZero
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have hDEstimate : D h = -(u 2 / u 3) * c := hDerivAux10
  have hvDerivH : v (D h) = v (a * τ ^ 2) := by
    rw [hDEstimate, map_mul, Valuation.map_neg, hLastPair, one_mul, hc]
  have L := (hEstimates K F D u hu v δ Q hTwoVal (S.ap d) hDiff g h g hg0 hhNonneg2 hg0).2.2.2 hValH.le hvOneAddH
  rw [hga] at L
  set E := (1 + h) ^ 2 * quadraticSymbol D δ Q g (1 + h) - h ^ 2 * quadraticSymbol D δ Q g h - h * a * (logDeriv2 D h - a)
    with hEEq
  have hEvalEq6 : quadraticSymbol D δ Q g (1 + h) = auxiliaryExpression D δ Q u := by
    rw [hOneAddEq]
    rfl
  have key : (h * halfSymbol D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * auxiliaryExpression D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [hEEq, hEvalEq6]
    have hBlockLe : logDeriv2 D h = D h / h := rfl
    simp only [quadraticSymbol, hga, hBlockLe]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, hvDerivH, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have haPos : 0 < S.projectedUnitValuation (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr hBaseBlockNeZero) 2
  have valuation_second_log_deriv_diff_eq_one : v ((1 + h) ^ 2 * auxiliaryExpression D δ Q u) < T := by
    rw [map_mul, map_pow, hvOneAddH, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have b2 : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (halfSymbol D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.projectedUnitValuation (halfSymbol D δ g (1 + h)) ≤ S.projectedUnitValuation a := by rw [hOneAddEq]; exact hj
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation (halfSymbol D δ g (1 + h)) * S.projectedUnitValuation a ≤
          S.projectedUnitValuation 2 * S.projectedUnitValuation a * S.projectedUnitValuation a := by gcongr
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation a * S.projectedUnitValuation a) := mul_assoc _ _ _
        _ < S.projectedUnitValuation a * S.projectedUnitValuation a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hBaseBlockNeZero hBaseBlockNeZero)) hwTwoLtOne
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hBaseBlockNeZero hBaseBlockNeZero)) hwTwoLtOne
  have first_index_card_le_two_pow_T : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left haPos hHtBound
  have first_construction_cost_le_size : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, hvDerivH]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact hDiff.bound g
    have hOff2 : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hValANonzero) (pow_ne_zero 2 hvTauNeZero))
      have hSq : v τ ^ 2 < 1 := pow_lt_one₀ zero_le hvTauAux two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos hSq
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := hOff2
  have hUpperBound10 : S.projectedUnitValuation (h ^ 2 * a ^ 2) < S.projectedUnitValuation (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left haPos (by rw [map_pow]; exact pow_lt_one₀ zero_le hHtBound two_ne_zero)
  have first_size_le_two_pow_T : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ hUpperBound10)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact hDiff.bound h
  have hFirstBound : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left haPos hHtBound))
    rw [map_mul, map_mul, hvDerivH, map_mul, map_mul, map_pow, map_pow]
    have hSq : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le hvTauAux two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * auxiliaryExpression D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt valuation_second_log_deriv_diff_eq_one
        b2) first_index_card_le_two_pow_T) first_construction_cost_le_size) first_size_le_two_pow_T) hFirstBound
  have hsq : v (h * halfSymbol D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact eq_of_sq_eq3 _ _ hsq

theorem lt_one_of_order_pos_ne (γ : Γ) (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem square_root_val_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir)
    (hDiffAt : 0 < secondaryOrder (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * logDeriv2 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * logDeriv2 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : IsApproximateDerivation2 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hLastPair : S.w d (u 2 / u 3) = 1 := (pair_sum_bound_closed hS d 2 3).1
  have huSumZero : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hhAux : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination huSumZero
  rw [neg_div] at hI
  set v := S.w d with hWitness
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hhNonneg2 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hDeltaNonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, hDeltaNonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have auxiliaryBlockCompatibility : h * halfSymbol D δ g h - h * halfSymbol D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [halfSymbol, symbol, map_neg]
    field_simp
    ring
  have hDEstimate : v (D h) = v (logDeriv2 D (u 2 / u 3)) := by
    rw [hhAux, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, logDeriv2,
      map_div₀ v, hLastPair, div_one]
  have hdiff : v (h * halfSymbol D δ g h - h * halfSymbol D δ (-g) h) ≤ v (logDeriv2 D (u 2 / u 3)) := by
    rw [auxiliaryBlockCompatibility, ← hDEstimate, map_div₀, map_mul, map_mul]
    have hNonzero : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr hNonzero), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have hTauNonneg : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := squareStep_val_identity S d hτ.2.1 (pow_ne_zero 2 hTauNonneg) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [size2]
    rfl)
  have hc : v (logDeriv2 D (u 2 / u 3)) = v (logDeriv2 D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (logDeriv2 D (u 2 / u 3) - logDeriv2 D g * τ ^ 2) = v (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D g) := by
          rw [mul_comm (logDeriv2 D g)]
      _ < _ := hlt
  have hvTauAux : v τ < 1 := lt_one_of_order_pos_ne _ ((_root_.map_ne_zero _).mpr hTauNonneg)
    (by rw [hWitness, S.size, hτ.2.2.1]; simp [size2]; rfl) hDiffAt
  have ha0 : v (logDeriv2 D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have hvTauNonzero : v τ ≠ 0 := (_root_.map_ne_zero _).mpr hTauNonneg
  have hUpper : v (logDeriv2 D g * τ ^ 2) < v (τ * logDeriv2 D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (logDeriv2 D g) * (v τ * v τ) = v τ * (v τ * v (logDeriv2 D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (logDeriv2 D g)) :=
          mul_lt_mul_of_pos_right hvTauAux (zero_lt_iff.mpr (mul_ne_zero hvTauNonzero ha0))
      _ = v τ * v (logDeriv2 D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) hUpper


theorem exists_repr_ne_zero2 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem dim_repr (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [size2]

theorem order_repr (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [secondaryOrder]

theorem repr_mul (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem dim_order_mul_ne (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, m, rfl⟩ := exists_repr_ne_zero2 x hx
  obtain ⟨b, k, rfl⟩ := exists_repr_ne_zero2 y hy
  rw [repr_mul]
  constructor
  · simp only [dim_repr]
  · simp only [order_repr]
    ring

theorem dim_order_pow_ne (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, dim_repr, order_repr]
    simp
  | succ n ih =>
    rw [pow_succ, (dim_order_mul_ne _ _ (pow_ne_zero _ hx) hx).1,
      (dim_order_mul_ne _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem order_le_of_le_dim_eq (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : size2 x = size2 y) :
    y ≠ 0 ∧ secondaryOrder y ≤ secondaryOrder x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := exists_repr_ne_zero2 x hx
  obtain ⟨b, k, rfl⟩ := exists_repr_ne_zero2 y hy
  simp only [dim_repr] at hl
  simp only [order_repr]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem pow_fifty_six_bound (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : size2 R = 14 * size2 e) (heAux : size2 e = 7 * size2 α)
    (hLe3 : size2 t = 0) (reduction_main2 : secondaryOrder e = 7 * secondaryOrder α) :
    secondaryOrder R ≤ 14 * secondaryOrder e + 56 * secondaryOrder t := by
  have hPowAux4 : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := dim_order_mul_ne t α ht hα
  have h2 := dim_order_pow_ne e he 6
  have h3 := dim_order_pow_ne (t * α) hPowAux4 56
  have h4 := dim_order_mul_ne (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ hPowAux4)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hPowAux4)
  have hl : size2 (e ^ 6 * (t * α) ^ 56) = size2 R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, heAux, hLe3]
    push_cast
    ring
  have h5 := (order_le_of_le_dim_eq _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end Aux7

theorem level_upper_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 0 u) < f670928 D (S.w d) u) :
    directionalRadiusOrder u S d ≤ 14 * secondaryOrder (f670928 D (S.w d) u) + 56 * parameterOrderBound S τ d := by
  open Aux7 in
  obtain ⟨hCNonneg, hCProp⟩ := level_contradiction_closed hS hτ
  have hNonneg := squareStep_level_bound_closed hS
  rw [max_eq_left hIndexJ, hCNonneg, ← pow_mul] at hNonneg
  obtain ⟨hj0, hjBound2⟩ := Aux7.encoded_level_bound_closed hS hτ hIndexJ
  have hH := Aux7.step_val_bound_closed hS hτ hNonneg hj0 d
  have hDiff := coord_bound_of_step_closed hS hτ d
  have hDiffAt := Aux7.dir_bound_closed hS hτ d hd hDiff
  have hI := Aux7.square_step_contradiction hS hτ d hDiffAt hH (hjBound2 d)
  have hJ2 := Aux7.square_root_val_closed hS hτ d hDiffAt hI
  have hE := Aux7.shift_bound_closed hS d hd
  rw [hJ2, map_mul] at hE
  have hD := Aux7.weight_bound_closed hS hIndexJ d
  obtain ⟨hNonzero, hlg⟩ := hCProp d
  have hTauNonneg : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hPos12 : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr hTauNonneg
  have hα : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have hLe3 : size2 (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [size2]
    rfl
  have reduction_main2 : secondaryOrder (f670928 D (S.w d) u) = 7 * secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [hDiff, min_eq_left hDiffAt.le]
    ring
  have hk := Aux7.pow_fifty_six_bound _ _ _ _ hNonzero hPos12 hα hE hD hlg hLe3 reduction_main2
  have hOrderTauBound : secondaryOrder (S.w d τ) ≤ parameterOrderBound S τ d := le_max_of_le_left (le_max_right _ _)
  show secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) ≤ _
  omega

theorem le_iff_dim_order3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem lt_of_dim_lt_right2 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (le_iff_dim_order3 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem order_ge_of_le_dim_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : size2 x = size2 y) :
    secondaryOrder y ≤ secondaryOrder x := by
  rcases (le_iff_dim_order3 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem dim_order_mul_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [size2, secondaryOrder, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem dim_order_one_ne : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [size2, secondaryOrder, dif_neg h]
  constructor <;> rfl

theorem dim_order_pow_nonzero {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simpa using dim_order_one_ne
  | succ n ih =>
    rw [pow_succ, (dim_order_mul_nonzero (pow_ne_zero n hx) hx).1,
      (dim_order_mul_nonzero (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem dim_order_inv3 {x : Γ} (hx : x ≠ 0) : size2 x⁻¹ = -size2 x ∧ secondaryOrder x⁻¹ = -secondaryOrder x := by
  have h := dim_order_mul_nonzero hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, dim_order_one_ne.1, dim_order_one_ne.2] at h
  constructor <;> linarith [h.1, h.2]

theorem squareStep_next_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hgh : S.projectedUnitValuation g <
        S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hdNonneg : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using hdNonneg
  apply lt_of_dim_lt_right2 hdNonneg
  rw [S.size, S.size]
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((le_iff_dim_order3 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.real2, S.real2]⟩

theorem squareStep_prev_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hgh : S.projectedUnitValuation (g - h) <
        S.projectedUnitValuation h) : S.w d g = S.w d h := by
  have := squareStep_next_bound S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem pair_val_lower_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) :
    (∀ i, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u) ∧ (∀ d i, S.w d (u i) = n746359 (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : AllPairSumsBelowMax S.projectedUnitValuation u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
  have hnA : n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u k) := hk
  have h0 : ∀ i, S.projectedUnitValuation (u i) = S.projectedUnitValuation (u k) := by
    intro i
    have h1 : S.projectedUnitValuation (u i + u k) < S.projectedUnitValuation (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.projectedUnitValuation (u i - -u k) < S.projectedUnitValuation (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [squareStep_prev_bound S d h1, Valuation.map_neg]
  have hnd : ∀ d, n746359 (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply squareStep_next_bound S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem sup_comp_perm2 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem compat_of_hu_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) : NondegenerateSolution D (permutePairing 1 u) := by
  have e : ∀ i, permutePairing 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, permutePairing 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem coords_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    n746359 w (permutePairing 1 u) = n746359 w u ∧ f670928 D w (permutePairing 1 u) = f670928 D w u := by
  have hA : n746359 w (permutePairing 1 u) = n746359 w u :=
    sup_comp_perm2 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (permutePairing 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← sup_comp_perm2 (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (permutePairing 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem logDeriv_div_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [logDeriv2]
  rw [e']
  field_simp

theorem coords_deriv_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : NondegenerateSolution D u) (hU : ∀ i, w (u i) = n746359 w u) :
    f670928 D w u = max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) ^ 7 ∧
      w (logDeriv2 D (u 1 / u 3)) ^ 7 ≤ o153732 D w (permutePairing 1 u) := by
  have hNonzero := hu.ne
  have hnNonneg : n746359 w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hpp : ∀ i j, pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 hnNonneg), sq]
    ac_rfl
  have hx : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i / u 3) - logDeriv2 D (u j / u 3) := by
    intro i j
    rw [logDeriv_div_nonzero D (hNonzero i) (hNonzero j), logDeriv_div_nonzero D (hNonzero i) (hNonzero 3),
      logDeriv_div_nonzero D (hNonzero j) (hNonzero 3)]
    ring
  have hx3 : logDeriv2 D (u 3 / u 3) = 0 := by simp [logDeriv2, div_self (hNonzero 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self hnNonneg]
  have hMulBlockEqDeriv : ∀ k, u k / u 3 * logDeriv2 D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (hNonzero k) (hNonzero 3)
    simp only [logDeriv2]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [hNonzero 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * logDeriv2 D (u 0 / u 3) =
      -(u 1 / u 3 * logDeriv2 D (u 1 / u 3)) - u 2 / u 3 * logDeriv2 D (u 2 / u 3) := by
    rw [hMulBlockEqDeriv, hMulBlockEqDeriv, hMulBlockEqDeriv, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) with hM
  have hMBound : w (logDeriv2 D (u 0 / u 3)) ≤ M := by
    have : w (logDeriv2 D (u 0 / u 3)) = w (u 0 / u 3 * logDeriv2 D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (logDeriv2 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact hMBound
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have hNormV : n746359 w (permutePairing 1 u) = n746359 w u := (coords_deriv_bound D u w).1
    have e2 : permutePairing 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have e3 : permutePairing 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have hvAux6 : pp D w (permutePairing 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, e3, hNormV]
    rw [← hpp, ← hvAux6]
    exact le_max_right _ _

theorem deriv_val_le_of_alg {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h) := by
  have hDeltaNonneg : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, hDeltaNonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have hWeightAux4 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hGauge : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : halfSymbol D δ (-g) h - halfSymbol D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [halfSymbol, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, logDeriv2, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero hWeightAux4 hGauge)]

theorem squareStep_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.projectedUnitValuation (halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h) ≤ max (S.projectedUnitValuation
        (logDeriv2 D g)) (S.projectedUnitValuation (logDeriv2 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hWeightAux4 : S.projectedUnitValuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.projectedUnitValuation ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.projectedUnitValuation (S.δ d x - S.δ0 x - φ * D x) * (S.projectedUnitValuation 2 * S.projectedUnitValuation x)⁻¹
        ≤ (S.projectedUnitValuation 2 * S.projectedUnitValuation x) * (S.projectedUnitValuation 2 *
            S.projectedUnitValuation x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero hWeightAux4 hx')
  have key : halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * logDeriv2 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * logDeriv2 D g := by
    simp only [halfSymbol, symbol, logDeriv2]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem level_lower_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤
        f670928 D S.projectedUnitValuation u) :
    pairingGrowth D S.projectedUnitValuation S.δ0 u = f670928 D S.projectedUnitValuation u ^ 14 := by
  have hDataZ : ¬ HasSubmaximalPairing D S.projectedUnitValuation u := hS.2.2.2.2.2.2.1
  rw [ArithmeticCore.DiophantineExamples.pairingGrowth, dif_neg hDataZ]
  have hm : max (f670928 D S.projectedUnitValuation u) (Finset.univ.sup fun k =>
      normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k)) =
      f670928 D S.projectedUnitValuation u := max_eq_left hIndexJ
  rw [hm]

theorem coord_val_eq_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir) :
    S.w d (logDeriv2 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) ∧ size2 (S.w d τ) = 0 ∧
      S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.projectedUnitValuation (τ ^ 2 * logDeriv2 D (u 1 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * logDeriv2 D (u 1 / u 3) + (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) =
      logDeriv2 D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.projectedUnitValuation hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [squareStep_prev_bound S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact dim_order_one_ne.1

theorem order_lower_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) :
    S.projectedUnitValuation (halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
  have hu : NondegenerateSolution D u := hS.2.1
  have hU := (pair_val_lower_closed hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  have hc : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have h1 : S.projectedUnitValuation (τ ^ 2 * logDeriv2 D (u 1 / u 3)) = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) <
        S.projectedUnitValuation (τ ^ 2 * logDeriv2 D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.projectedUnitValuation h3
    have e : τ ^ 2 * logDeriv2 D (u 1 / u 3) + (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) =
        logDeriv2 D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : f670928 D S.projectedUnitValuation u = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    rw [(coords_deriv_val_le D u S.projectedUnitValuation hu hU).1, hc, max_self]
  have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hk : normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 0) ≤ approxDefect D S.projectedUnitValuation S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : normalizedRankWeight D S.projectedUnitValuation S.δ0 u = S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 /
      u 3) (u 2 / u 3)) ^ 7 := by
    unfold normalizedRankWeight
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have hJ3 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    have h7 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans hIndexJ
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, halfSymbol D S.δ0 g h = -halfSymbol D S.δ0 h g := by
    intro g h; unfold halfSymbol symbol; ring
  have hom_neg : ∀ g : F, logDeriv2 D (-g) = logDeriv2 D g := by
    intro g; unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with hgDef
  set h := u 2 / u 3 with hDef2
  have d1 := deriv_val_le_of_alg K D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection h2 hg (neg_ne_zero.mpr hh)
  have d2 := deriv_val_le_of_alg K D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection h2 hh hg
  rw [hom_neg] at d1
  have e3 : halfSymbol D S.δ0 (-g) (-h) = halfSymbol D S.δ0 g h + (halfSymbol D S.δ0 (-g) (-h) - halfSymbol D S.δ0 g (-h)) -
      (halfSymbol D S.δ0 (-h) g - halfSymbol D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [e3, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ hJ3 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem pair_val_eq_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir) :
    S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
  have hA := squareStep_level_bound_closed hS
  have hU := (pair_val_lower_closed hS).1
  have hj := order_lower_bound_closed hS hτ hIndexJ
  have hc := (coord_val_eq_closed hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, hLocalSpec17⟩, -⟩ := hL
  have hep := (coords_deriv_val_le D u S.projectedUnitValuation hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have h0 : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left hIndexJ, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := fun x => by
    simp only [logDeriv2, map_neg, neg_div_neg_eq]
  have e1 : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : logDeriv2 D (-u 2 / u 3) = logDeriv2 D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hPlace : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) ≤
      S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    hLocalSpec17 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have hAtomCount2 : size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := hPlace
      _ ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hAtomCount2 2) _
      _ < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : auxiliaryExpression D (S.δ d) (q d) u = auxiliaryExpression D S.δ0 q0 u + (auxiliaryExpression D (S.δ d)
      (q d) u - auxiliaryExpression D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem eq_of_dim_order_eq_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder x = secondaryOrder y) : x = y :=
  le_antisymm ((le_iff_dim_order3 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((le_iff_dim_order3 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem lt_of_order_gt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder y < secondaryOrder x) : x < y :=
  not_le.mp fun h => by
    rcases (le_iff_dim_order3 hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem dim_le_of_le_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  rcases (le_iff_dim_order3 hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem squareStep_order_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) :
    size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((le_iff_dim_order3 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.real2, S.real2]⟩

theorem step_order_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * halfSymbol D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ := by
  have hu : NondegenerateSolution D u := hS.2.1
  have hO : AllPairSumsBelowMax S.projectedUnitValuation u := hS.2.2.2.2.2.2.2
  have hDiff : QuadraticCorrectionBounds (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨hU3, hUAux3, hNondeg⟩ := pair_val_lower_closed hS
  obtain ⟨hct, hlt, hc0⟩ := coord_val_eq_closed hS hτ d
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hValPos9 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have hBaseUThreePos : 0 < S.projectedUnitValuation (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, hUAux3 d 1, hUAux3 d 3, div_self]
    rw [← hUAux3 d 3]; exact hValPos9.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have hNonneg6 : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have hFormula5 : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [hFormula5, neg_div]; ring
  have hDBound6 : D b = -(u 1 / u 3 * logDeriv2 D (u 1 / u 3)) := by
    rw [hFormula5, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, logDeriv2,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have hDerivVal3 : S.w d (D b) = S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [hDBound6, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have hwOneAddB : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ hValPos9, hUAux3 d 3, ← hUAux3 d 2]
    exact hNondeg d 0 2
  have hDimBNeg : size2 (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.projectedUnitValuation b < S.projectedUnitValuation 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ hBaseUThreePos, hU3 3]
      exact hO 0 2
    have := squareStep_order_bound S hNonneg6 h0
    rwa [Valuation.map_one, dim_order_one_ne.1] at this
  have hPow20 : S.projectedUnitValuation 2 < S.projectedUnitValuation 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have hTwoPow : S.w d 2 < 1 := by
    simpa using squareStep_next_bound S d hPow20
  have hDimTwoNeg : size2 (S.w d 2) < 0 := by
    rw [S.size]
    have := squareStep_order_bound S hTwoNe2 hPow20
    rwa [Valuation.map_one, dim_order_one_ne.1] at this
  have ha0 : logDeriv2 D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hPos12 : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have hOrderNonpos2 : secondaryOrder (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (le_iff_dim_order3 hPos12 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, dim_order_one_ne.1], by rw [dim_order_one_ne.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hOrdEq2 : logDeriv2 D (-u 2 / u 3) = logDeriv2 D (u 2 / u 3) := by
    simp only [logDeriv2, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : logDeriv2 D (-u 1 / u 3) = logDeriv2 D (u 1 / u 3) := by
    simp only [logDeriv2, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hValNegRatioEq : S.w d (logDeriv2 D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by rw [hOrdEq2, hct]
  have hValNegRatioNeZero : S.w d (logDeriv2 D (-u 2 / u 3)) ≠ 0 := by
    rw [hValNegRatioEq]; exact mul_ne_zero (pow_ne_zero 2 hPos12) hx0
  have hDimComparison : size2 (S.w d (logDeriv2 D (-u 2 / u 3))) = size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [hValNegRatioEq, (dim_order_mul_nonzero (pow_ne_zero 2 hPos12) hx0).1, (dim_order_pow_nonzero hPos12 2).1, hlt]; ring
  have hEvalBNe2 : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr hNonneg6
  have hwTwoNeZero : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr hTwoNe2
  have hEstimates := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) hDiff (-u 2 / u 3) b 1
    hU hNonneg6 one_ne_zero
  have hE := hEstimates.2.2.2 hbv.le hwOneAddB
  have hLogDeriv : D b = b * logDeriv2 D b := by rw [logDeriv2, mul_div_cancel₀ _ hNonneg6]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 hNonneg6)
  have auxiliaryBlockCompatibility : (b * halfSymbol D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(logDeriv2 D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) b -
          b * logDeriv2 D (-u 2 / u 3) * (logDeriv2 D b - logDeriv2 D (-u 2 / u 3))) + b * logDeriv2 D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * logDeriv2 D (-u 2 / u 3) ^ 2) + -(b * logDeriv2 D (-u 2 / u 3) * D b)) := by
    simp only [quadraticSymbol]
    linear_combination (logDeriv2 D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * logDeriv2 D b) +
      b * logDeriv2 D (-u 2 / u 3)) * hLogDeriv - logDeriv2 D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(logDeriv2 D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, hValNegRatioEq, hDerivVal3]
  have hT0 : S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hPos12) hx0) hx0
  have hRightAux : size2 (S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3))) = 2
      * size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [(dim_order_mul_nonzero (mul_ne_zero (pow_ne_zero 2 hPos12) hx0) hx0).1,
      (dim_order_mul_nonzero (pow_ne_zero 2 hPos12) hx0).1, (dim_order_pow_nonzero hPos12 2).1, hlt]
    ring
  have hBaseGe : secondaryOrder (S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3))) = 2
      * secondaryOrder (S.w d τ) + 2 * secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [(dim_order_mul_nonzero (mul_ne_zero (pow_ne_zero 2 hPos12) hx0) hx0).2,
      (dim_order_mul_nonzero (pow_ne_zero 2 hPos12) hx0).2, (dim_order_pow_nonzero hPos12 2).2]
    push_cast; ring
  have hx2 : S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    refine lt_of_order_gt (pow_ne_zero 2 hx0) hT0 ?_ ?_
    · rw [hRightAux, (dim_order_pow_nonzero hx0 2).1]; push_cast; ring
    · rw [hBaseGe, (dim_order_pow_nonzero hx0 2).2]; push_cast; omega
  have hHAux6 : S.w d (auxiliaryExpression D (S.δ d) (q d) u) < S.w d (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    have h := pair_val_eq_closed hS hτ hIndexJ d
    rw [← Valuation.map_pow] at h
    have h' := squareStep_next_bound S d h
    rwa [Valuation.map_pow] at h'
  have hTripleFormEqHeight : quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = auxiliaryExpression D (S.δ d) (q d) u := by
    rw [h1b]; simp only [auxiliaryExpression, quadraticSymbol, halfSymbol, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, hwOneAddB, one_pow, one_mul, hTripleFormEqHeight]
    exact lt_trans hHAux6 hx2
  have hJAux2 : S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      size2 (S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    by_cases hz : halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.projectedUnitValuation (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : halfSymbol D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [halfSymbol, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := squareStep_val_eq S d hTwoNe2 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, hOrdEq2, hc0, max_self] at hc
      have hj := order_lower_bound_closed hS hτ hIndexJ
      rw [← sub_add_cancel (halfSymbol D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (halfSymbol D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact dim_le_of_le_nonzero ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * quadraticSymbol D (S.δ d) (q d) (-u 2 / u 3) b -
          b * logDeriv2 D (-u 2 / u 3) * (logDeriv2 D b - logDeriv2 D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (logDeriv2 D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr hValNegRatioNeZero) (le_max_right _ _)).ne'
    have hlm : size2 (max (S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (logDeriv2 D (-u 2 / u 3))))
        ≤ size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
      rcases le_total (S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (logDeriv2 D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, hDimComparison]
      · rw [max_eq_left h]
        rcases hJAux2 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) hValNegRatioNeZero
        · exact h'
    apply lt_of_dim_lt_right2 hT0
    rw [(dim_order_mul_nonzero (mul_ne_zero hwTwoNeZero hm0) hValNegRatioNeZero).1,
        (dim_order_mul_nonzero hwTwoNeZero hm0).1, hDimComparison, hRightAux]
    linarith
  have hScaledBound : S.w d (b * logDeriv2 D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply lt_of_dim_lt_right2 hT0
    rw [(dim_order_mul_nonzero hEvalBNe2 (pow_ne_zero 2 hValNegRatioNeZero)).1,
        (dim_order_pow_nonzero hValNegRatioNeZero 2).1, hDimComparison, hRightAux]
    push_cast; linarith
  have total_degree_aeval_le_sq : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, hDerivVal3]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (hDiff.bound _)
  have tensor_map_ringHom : S.w d (-(q d b * logDeriv2 D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (hDiff.bound b) le_rfl) ?_
    apply lt_of_dim_lt_right2 hT0
    rw [(dim_order_mul_nonzero (pow_ne_zero 2 hEvalBNe2) (pow_ne_zero 2 hValNegRatioNeZero)).1, (dim_order_pow_nonzero hEvalBNe2 2).1,
      (dim_order_pow_nonzero hValNegRatioNeZero 2).1, hDimComparison, hRightAux]
    push_cast; linarith
  have atomEval : S.w d (-(b * logDeriv2 D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, hDerivVal3]
    apply lt_of_dim_lt_right2 hT0
    rw [(dim_order_mul_nonzero (mul_ne_zero hEvalBNe2 hValNegRatioNeZero) hx0).1,
        (dim_order_mul_nonzero hEvalBNe2 hValNegRatioNeZero).1, hDimComparison, hRightAux]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) hScaledBound) total_degree_aeval_le_sq) tensor_map_ringHom) atomEval
  rw [← hM] at hR
  have hsq : S.w d (b * halfSymbol D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))
      * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, auxiliaryBlockCompatibility, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have hProductNonzero : S.w d (b * halfSymbol D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hT0 hsq.symm
  have hPosAux5 : S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 hPos12
  have hbj : S.w d (b * halfSymbol D (S.δ d) (-u 2 / u 3) b) = S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg size2 hsq
    have ho := congrArg secondaryOrder hsq
    rw [(dim_order_pow_nonzero hProductNonzero 2).1, hRightAux] at hl
    rw [(dim_order_pow_nonzero hProductNonzero 2).2, hBaseGe] at ho
    refine eq_of_dim_order_eq_nonzero hProductNonzero hPosAux5 ?_ ?_
    · rw [(dim_order_mul_nonzero hx0 hPos12).1, hlt]; push_cast at hl; linarith
    · rw [(dim_order_mul_nonzero hx0 hPos12).2]; push_cast at ho; omega
  have hneg := deriv_val_le_of_alg K D (S.w d) (S.δ d) (S.ap d) hTwoNe2 (div_ne_zero hu2 hu3) hNonneg6
  rw [← neg_div] at hneg
  have hUpper : S.w d (b * (halfSymbol D (S.δ d) (-u 2 / u 3) b - halfSymbol D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * halfSymbol D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (halfSymbol D (S.δ d) (-u 2 / u 3) b - halfSymbol D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (logDeriv2 D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (logDeriv2 D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← hLogDeriv, hDerivVal3]
      _ < S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ := lt_of_order_gt hx0 hPosAux5
          (by rw [(dim_order_mul_nonzero hx0 hPos12).1, hlt, add_zero])
          (by rw [(dim_order_mul_nonzero hx0 hPos12).2]; omega)
  have e2 : b * halfSymbol D (S.δ d) (u 2 / u 3) b = b * halfSymbol D (S.δ d) (-u 2 / u 3) b -
      b * (halfSymbol D (S.δ d) (-u 2 / u 3) b - halfSymbol D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ hUpper, hbj]

theorem level_order_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) (d : S.Dir) (hd : o153732 D (S.w d) (permutePairing 1 u) < f670928 D (S.w d) u) :
    symbolOrMinorSize D (S.w d) (S.δ d) (permutePairing 1 u) =
      S.w d ((u 0 + u 2) / u 3 * halfSymbol D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      pairMaxRatio (S.w d) (permutePairing 1 u) = 1 := by
  have hu : NondegenerateSolution D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := pair_val_lower_closed hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := coords_deriv_bound D u (S.w d)
  have e0 : permutePairing 1 u 0 = u 0 := rfl
  have e1 : permutePairing 1 u 1 = u 2 := rfl
  have e2 : permutePairing 1 u 2 = u 1 := rfl
  have e3 : permutePairing 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : n746359 (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have hApprox4 : LocalConfiguration D (S.w d) (permutePairing 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, e3, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, if_pos hApprox4, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, permutePairing 1 u i) * scaledPairSumHalfSymbol D (S.δ d) (permutePairing 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * halfSymbol D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [scaledPairSumHalfSymbol, Fin.prod_univ_four, e0, e1, e2, e3]
      field_simp
    have hBase4 : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, hBase4, mul_one, Valuation.map_pow]
  · rw [pairMaxRatio, hnA, e0, e1, e2, e3, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem step_dim_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 1 u) < f670928 D (S.w d) u) :
    directionalRadiusOrder u S d ≤ 14 * secondaryOrder (f670928 D (S.w d) u) + 56 * parameterOrderBound S τ d := by
  have hu : NondegenerateSolution D u := hS.2.1
  have hTwoPow : S.w d 2 < 1 := by
    have h := squareStep_next_bound S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have hDiff : QuadraticCorrectionBounds (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) hDiff
  have hPermutedSpec := hS.1.2.1 K F D (permutePairing 1 u) (compat_of_hu_bound hu) (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) hDiff
  obtain ⟨_, hFEq7⟩ := coords_deriv_bound D u (S.w d)
  have hRadius : pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) (permutePairing 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact hPermutedSpec.2.2 (by rw [hFEq7]; exact hd)
  obtain ⟨hU3, hUAux3, -⟩ := pair_val_lower_closed hS
  obtain ⟨hc', hlt, hc0⟩ := coord_val_eq_closed hS hτ d
  have hxd : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := coords_deriv_val_le D u (S.w d) hu (hUAux3 d)
    have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) (permutePairing 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) ≤ 1 * S.w d (logDeriv2 D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hFrameMul : f670928 D (S.w d) u = (S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7 := by
    rw [(coords_deriv_val_le D u (S.w d) hu (hUAux3 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have hPos10 : f670928 D S.projectedUnitValuation u = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    rw [(coords_deriv_val_le D u S.projectedUnitValuation hu hU3).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have hScaleAux27 := level_lower_bound_closed hS hIndexJ
  obtain ⟨hjs, hFourK⟩ := level_order_bound_closed hS d hd
  have hKey5 := step_order_contradiction hS hτ hIndexJ d ht
  have hC : (pairMaxRatio (S.w d) (permutePairing 1 u) * f670928 D (S.w d) (permutePairing 1 u)) ^ 6 *
      symbolOrMinorSize D (S.w d) (S.δ d) (permutePairing 1 u) ^ 8 ≤ pairingGrowth D (S.w d) (S.δ d) u := by
    rw [hRadius]
    unfold ArithmeticCore.DiophantineExamples.localValuationBound
    exact le_max_of_le_right (le_max_left _ _)
  rw [hFourK, one_mul, hFEq7, hFrameMul, hjs, hKey5] at hC
  have hA : S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have hBlockDep : (S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have hTupleAux : (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have hCBound2 := dim_order_mul_nonzero (pow_ne_zero 6 hBlockDep) (pow_ne_zero 8 hTupleAux)
  have hPoly := dim_order_pow_nonzero hBlockDep 6
  have hRatioPowEight := dim_order_pow_nonzero hTupleAux 8
  have hA' := dim_order_pow_nonzero hA 7
  have hB' := dim_order_pow_nonzero hB 7
  have hBetaPos2 := dim_order_mul_nonzero (pow_ne_zero 2 htd) hxd
  have hBLe := dim_order_mul_nonzero hxd htd
  have hSq := dim_order_pow_nonzero htd 2
  have hRNeZero : pairingGrowth D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hDimTotalEq : size2 (pairingGrowth D (S.w d) (S.δ d) u) = 98 * size2 (S.w d (logDeriv2 D (u 1 / u 3))) := by
    rw [hcont, hScaleAux27, hPos10, ← pow_mul, (dim_order_pow_nonzero hx0 _).1, S.size]
    push_cast; ring
  have reduction_main2 := order_ge_of_le_dim_eq (mul_ne_zero (pow_ne_zero 6 hBlockDep) (pow_ne_zero 8 hTupleAux)) hRNeZero hC (by
    rw [hDimTotalEq, hCBound2.1, hPoly.1, hRatioPowEight.1, hA'.1, hB'.1, hBetaPos2.1, hBLe.1, hSq.1, hlt]
    push_cast; ring)
  rw [hCBound2.2, hPoly.2, hRatioPowEight.2, hA'.2, hB'.2, hBetaPos2.2, hBLe.2, hSq.2] at reduction_main2
  have hOrderNonpos2 : secondaryOrder (S.w d τ) < 0 := by
    have h1 := order_ge_of_le_dim_eq one_ne_zero htd ht.le (by rw [dim_order_one_ne.1, hlt])
    rw [dim_order_one_ne.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (le_iff_dim_order3 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, dim_order_one_ne.1], by rw [dim_order_one_ne.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have htLower : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : parameterOrderBound S τ d = -secondaryOrder (S.w d τ) := by
    unfold parameterOrderBound
    rw [htLower]
    omega
  have hFactor : directionalRadiusOrder u S d = secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) := rfl
  rw [hFactor, hk, hFrameMul, (dim_order_pow_nonzero hA 7).2, hBetaPos2.2, hSq.2]
  push_cast at reduction_main2 ⊢
  linarith

theorem le_iff_dim_order_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ size2 x < size2 y ∨ (size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem dim_order_mul_pair {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem dim_order_one_pair : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := dim_order_mul_pair h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem dim_order_pow_pair {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simpa using dim_order_one_pair
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := dim_order_mul_pair (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_dim_lt_nonzero {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (le_iff_dim_order_nonzero hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem dim_lt_of_lt_order_zero_both {x y : Γ} (hx : x ≠ 0) (hxo : secondaryOrder x = 0) (hyo : secondaryOrder y = 0) (h : x < y) :
    size2 x < size2 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (le_iff_dim_order_nonzero hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((le_iff_dim_order_nonzero hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem order_ge_of_dim_eq_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (h : x ≤ y) :
    secondaryOrder y ≤ secondaryOrder x := by
  rcases (le_iff_dim_order_nonzero hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem squareStep_dir_val {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y)
        (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hyStep : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr hyStep
  apply lt_of_dim_lt_nonzero hyStep
  rw [S.size d x, S.size d y]
  exact dim_lt_of_lt_order_zero_both ((Valuation.ne_zero_iff _).mpr hx) (S.real2 x) (S.real2 y) h

theorem squareStep_shift_val {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation (x - y) < S.projectedUnitValuation y)
        (d : S.Dir) : S.w d x = S.w d y := by
  have h' := squareStep_dir_val S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem squareStep_weight_val {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {u : Fin 4 → F} (hO : AllPairSumsBelowMax S.projectedUnitValuation u) :
    (∀ i, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
  have hj' : n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u j) := hj
  have h1 : ∀ i, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u := by
    intro i
    have h : S.projectedUnitValuation (u i - -u j) < S.projectedUnitValuation (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.projectedUnitValuation h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.projectedUnitValuation (u i - -u 3) < S.projectedUnitValuation (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [squareStep_shift_val S h d, Valuation.map_neg]

theorem maxVal_of_const {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : n746359 w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem compat_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) :
        DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coords_val_sum_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    DiophantineExamples.pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := by
  unfold DiophantineExamples.pp
  rw [maxVal_of_const w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem coords_val_diff_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : n746359 w (u ∘ σ) = n746359 w u) :
    DiophantineExamples.f670928 D w (u ∘ σ) = DiophantineExamples.f670928 D w u := by
  have hp : ∀ i j, DiophantineExamples.pp D w (u ∘ σ) i j = DiophantineExamples.pp D w u (σ i) (σ j) := by
    intro i j; unfold DiophantineExamples.pp; rw [hn]; rfl
  unfold DiophantineExamples.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem logDeriv_inv_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold logDeriv2
  rw [h]
  field_simp
  ring

theorem compat_level_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {τ : F} (hu : DiophantineExamples.NondegenerateSolution D u)
    (hNBound : ∀ i, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u) (hτ : stepCompatibility u S τ) :
    DiophantineExamples.f670928 D S.projectedUnitValuation u = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 := by
  have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← hNBound 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.projectedUnitValuation (u k / u 3) = 1 := fun k => by rw [map_div₀, hNBound k, hNBound 3, div_self hnA]
  have hom : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) = S.projectedUnitValuation (D (u k / u 3)) := fun k => by
    unfold logDeriv2; rw [map_div₀, hg k, div_one]
  have hc : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : logDeriv2 D (u 2 / u 3) =
        (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) + τ ^ 2 * logDeriv2 D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.projectedUnitValuation (logDeriv2 D (u k / u 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.projectedUnitValuation (logDeriv2 D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.projectedUnitValuation (logDeriv2 D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold logDeriv2
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : DiophantineExamples.pp D S.projectedUnitValuation u 1 3 ≤ DiophantineExamples.f670928 D S.projectedUnitValuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [coords_val_sum_le D S.projectedUnitValuation u _ hnA hNBound] at hle
  refine le_antisymm ?_ hle
  unfold DiophantineExamples.f670928
  refine Finset.sup_le fun c _ => ?_
  show DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2 ≤ _
  rw [coords_val_sum_le D S.projectedUnitValuation u _ hnA hNBound]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    logDeriv_inv_mul D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace final_contradiction

theorem dim_le_of_le22 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  rcases (le_iff_dim_order_nonzero hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem compat_order_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {τ : F} (hu :
        DiophantineExamples.NondegenerateSolution D u)
    (hNBound : ∀ i, S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u) (hNBound2 : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : stepCompatibility u S τ) (d : S.Dir) (hNonzero : DiophantineExamples.f670928 D (S.w d) u ≠ 0) :
    size2 (DiophantineExamples.f670928 D (S.w d) u) ≤ 7 * size2 (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) := by
  have hwUThreeNeZero : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← hNBound 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D (S.w d) u c.1 c.2)
  have he : DiophantineExamples.f670928 D (S.w d) u = S.w d (logDeriv2 D (u c.1 / u c.2)) ^ 7 := by
    rw [← coords_val_sum_le D (S.w d) u _ hwUThreeNeZero (hNBound2 d)]; exact hc
  have hom : logDeriv2 D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at hNonzero; exact hNonzero rfl
  have hw0 : S.projectedUnitValuation (logDeriv2 D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.projectedUnitValuation (logDeriv2 D (u c.1 / u c.2)) ^ 7 ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 := by
    rw [← coords_val_sum_le D S.projectedUnitValuation u _ hnA hNBound, ← compat_level_bound hu hNBound hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := dim_le_of_le22 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(dim_order_pow_pair hw0 7).1, (dim_order_pow_pair ha0 7).1] at h7
  rw [he, (dim_order_pow_pair ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem encoded_order_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 2 u) < f670928 D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (logDeriv2 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by
  obtain ⟨hNBound, hNBound2⟩ := squareStep_weight_val S hS.2.2.2.2.2.2.2
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  have hwUThreeNeZero : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hTauDiffBound : S.projectedUnitValuation ((τ - 1) - (τ + 1)) < S.projectedUnitValuation (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have hTau3 : S.w d (τ - 1) = S.w d (τ + 1) := squareStep_shift_val S hTauDiffBound d
  have hom : logDeriv2 D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * logDeriv2 D (u 1 / u 3) + (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      logDeriv_inv_mul D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * logDeriv2 D (u 1 / u 3)) := by
    have h0 : S.projectedUnitValuation (logDeriv2 D (u 2 / u 3) - τ ^ 2 * logDeriv2 D (u 1 / u 3)) <
        S.projectedUnitValuation ((τ + 1) * (τ - 1) * logDeriv2 D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ hTauDiffBound, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact squareStep_dir_val S h0 d
  have hSection : S.w d (logDeriv2 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, hTau3, sq]
  refine ⟨?_, hSection⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hDimZero : size2 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact dim_order_one_pair.1
  have hOrderOne2 : secondaryOrder (S.w d (τ + 1)) ≤ 0 := by
    have := order_ge_of_dim_eq_le one_ne_zero hτ1 (by rw [hDimZero, dim_order_one_pair.1]) hlt
    rwa [dim_order_one_pair.2] at this
  have hOrderTauAddOneLe : secondaryOrder (S.w d (τ + 1)) ≤ min 0 (secondaryOrder (S.w d τ)) := by
    refine le_min hOrderOne2 ?_
    by_cases hneg : secondaryOrder (S.w d τ) < 0
    · have hTauNonneg : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [secondaryOrder] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (le_iff_dim_order_nonzero hTauNonneg         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, dim_order_one_pair.1] at h; exact lt_irrefl _ h
        · rw [dim_order_one_pair.2] at h';         omega
      exact (congrArg secondaryOrder (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact hOrderOne2.trans hneg
  have hXZero : S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7 ≤
      DiophantineExamples.o153732 D (S.w d) (permutePairing 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [coords_val_sum_le D (S.w d) (permutePairing 2 u) (S.w d (u 3)) hwUThreeNeZero (fun i => hNBound2 d _), ← hSection]
    exact le_of_eq (by simp [permutePairing, Equiv.swap_apply_def])
  have hNonzero : DiophantineExamples.f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hTauLocalAux := compat_order_bound hu hNBound hNBound2 hτ d hNonzero
  have hTauEstimate3 := coord_bound_of_step_closed hS hτ d
  obtain ⟨hm1, hHalfBound⟩ := dim_order_mul_pair (pow_ne_zero 2 hτ1) ha
  obtain ⟨hqLower, hTwoLe7⟩ := dim_order_pow_pair hτ1 2
  obtain ⟨hp1, hp2⟩ := dim_order_pow_pair hXZero 7
  have hla : size2 (S.w d (logDeriv2 D (u 1 / u 3))) = size2 (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) := S.size d _
  have hep : DiophantineExamples.f670928 D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7 := by
    rw [le_iff_dim_order_nonzero hNonzero (pow_ne_zero 7 hXZero), hp1, hp2, hm1, hHalfBound, hqLower, hTwoLe7, hDimZero]
    push_cast at hTauLocalAux hTauEstimate3 ⊢
    rcases lt_or_eq_of_le hTauLocalAux with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [hTauEstimate3]; nlinarith [hOrderTauAddOneLe]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem approx_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hhNonneg2 : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * logDeriv2 D h := by
  unfold symbol logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem approx_scalar_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (hhNonneg2 : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * logDeriv2 D h := by
  unfold symbol logDeriv2
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem pathApprox_neg_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have hdNonneg : δ 0 = 0 := by simpa using h0
  rw [hdNonneg, zero_sub] at hs
  have hFirst : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ hFirst)
  rw [Valuation.map_neg]; exact hs

theorem val_half_add_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem approx_error_div_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (hhNonneg2 : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) ∧
      w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [halfSymbol, h2]
  have e1 : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * logDeriv2 D h / 2 := by
    rw [← approx_sum_identity D δ hg hg' hhNonneg2]; unfold halfSymbol; ring
  have e2 : halfSymbol D δ (-1) h = -δ (-1) * logDeriv2 D h / 2 := by
    unfold halfSymbol; rw [approx_scalar_identity D δ hhNonneg2]
  rw [e1, e2]
  refine ⟨val_half_add_le w h2 _ _ ?_, val_half_add_le w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact pathApprox_neg_one_le w δ hA

theorem squareStep_coord_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) :
    S.projectedUnitValuation (halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h) ≤ max (S.projectedUnitValuation
        (logDeriv2 D g)) (S.projectedUnitValuation (logDeriv2 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hTwoPow3 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [hTwoPow3] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * logDeriv2 D h - (S.δ d h - S.δ0 h - φ * D h) / h * logDeriv2 D g := by
    simp only [symbol, logDeriv2]
    field_simp
    ring
  have hAux : halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * logDeriv2 D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * logDeriv2 D g) / 2 := by
    simp only [halfSymbol]
    rw [← sub_div, hsym]
  rw [hAux]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have hWeightAux4 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.projectedUnitValuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.projectedUnitValuation 2 := by
    intro x hx
    have hwx : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hWeightAux4)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h hhNonneg2)

theorem le_of_pow_seven_le {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem deriv_of_sq_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : logDeriv2 D (s * x) = logDeriv2 D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold logDeriv2
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem approx_prod_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  simp only [halfSymbol, symbol]
  ring

theorem approx_neg_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  simp only [halfSymbol, symbol, sub_self, zero_div]

theorem approx_error_pow_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {h : F}
    (hhNonneg2 : h ≠ 0) : w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) := by
  have e := (approx_error_div_le D w δ hA one_ne_zero one_ne_zero hhNonneg2).1
  rwa [one_mul, show halfSymbol D δ 1 h - halfSymbol D δ 1 h - halfSymbol D δ 1 h = -halfSymbol D δ 1 h by ring,
    Valuation.map_neg] at e

theorem approx_error_shift_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hhNonneg2 : h ≠ 0) {A : Γ} (hom : w (logDeriv2 D h) ≤ A)
    (h1 : w (halfSymbol D δ g h) ≤ A) (h2 : w (halfSymbol D δ g' h) ≤ A) : w (halfSymbol D δ (g * g') h) ≤ A := by
  have e := (approx_error_div_le D w δ hA hg hg' hhNonneg2).1
  rw [show halfSymbol D δ (g * g') h =
      (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) + halfSymbol D δ g h + halfSymbol D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem approx_error_sum_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {g h : F}
    (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) {A : Γ} (hom : w (logDeriv2 D h) ≤ A) (h1 : w (halfSymbol D δ g h) ≤ A) :
    w (halfSymbol D δ g⁻¹ h) ≤ A := by
  have e := (approx_error_div_le D w δ hA hg (inv_ne_zero hg) hhNonneg2).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := approx_error_pow_le D w δ hA hhNonneg2
  rw [show halfSymbol D δ g⁻¹ h =
      halfSymbol D δ 1 h - (halfSymbol D δ 1 h - halfSymbol D δ g h - halfSymbol D δ g⁻¹ h) - halfSymbol D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem approx_error_diff_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (hhNonneg2 : h ≠ 0) : w (halfSymbol D δ s h) ≤ w (logDeriv2 D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact approx_error_pow_le D w δ hA hhNonneg2
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (approx_error_div_le D w δ hA one_ne_zero one_ne_zero hhNonneg2).2

theorem approx_error_scale_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hhNonneg2 : h ≠ 0) {A : Γ} (hom : w (logDeriv2 D h) ≤ A)
    (h1 : w (halfSymbol D δ a h) ≤ A) (h2 : w (halfSymbol D δ b h) ≤ A) : w (halfSymbol D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine approx_error_shift_le D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) hhNonneg2 hom
    ((approx_error_diff_le D w δ hA hs hhNonneg2).trans hom) ?_
  exact approx_error_shift_le D w δ hA ha (inv_ne_zero hb) hhNonneg2 hom h1
    (approx_error_sum_le D w δ hA hb hhNonneg2 hom h2)

theorem approx_error_square_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : DiophantineExamples.normalizedRankWeight D w δ v = w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold DiophantineExamples.normalizedRankWeight
  rw [maxVal_of_const w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem level_dim_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) :
    (∀ i j, S.projectedUnitValuation (logDeriv2 D (u i / u j)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.projectedUnitValuation (halfSymbol D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.projectedUnitValuation
            (logDeriv2 D (u 1 / u 3)) ∧
          ∀ d, S.projectedUnitValuation (halfSymbol D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  obtain ⟨hNBound, -⟩ := squareStep_weight_val S hS.2.2.2.2.2.2.2
  have hnA : n746359 S.projectedUnitValuation u ≠ 0 := by rw [← hNBound 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := compat_level_bound hu hNBound hτ
  have hom : ∀ i j, S.projectedUnitValuation (logDeriv2 D (u i / u j)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    intro i j
    have hle : DiophantineExamples.pp D S.projectedUnitValuation u i j ≤ DiophantineExamples.f670928 D S.projectedUnitValuation u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [coords_val_sum_le D S.projectedUnitValuation u _ hnA hNBound, hep] at hle
    exact le_of_pow_seven_le hle
  have hk : ∀ k : Fin 4, S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    intro k
    have h1 : DiophantineExamples.normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k) ≤
        approxDefect D S.projectedUnitValuation S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => DiophantineExamples.normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [approx_error_square_le D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => hNBound _)] at h1
    exact le_of_pow_seven_le ((h1.trans hIndexJ).trans_eq hep)
  have hrZeroCond : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.projectedUnitValuation
      (logDeriv2 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have swapLabel : ∀ g h : F, S.projectedUnitValuation (halfSymbol D S.δ0 g h) = S.projectedUnitValuation
      (halfSymbol D S.δ0 h g) := fun g h => by
    rw [approx_prod_identity, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have hPowUpper4 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.projectedUnitValuation (halfSymbol D S.δ0 g g) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := fun g => by
      rw [approx_neg_identity, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.projectedUnitValuation (halfSymbol D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3)) :=
      fun b => by
        rw [hPowUpper4]; exact (approx_error_pow_le D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection (hr b)).trans (hom b 3)
    have one' : ∀ a, S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.projectedUnitValuation
        (logDeriv2 D (u 1 / u 3)) :=
      fun a => (swapLabel _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (swapLabel _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact hrZeroCond
    | 1, 3 => exact one' _
    | 2, 0 => exact (swapLabel _ _).trans_le r1
    | 2, 1 => exact (swapLabel _ _).trans_le hrZeroCond
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.projectedUnitValuation (halfSymbol D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.projectedUnitValuation
          (logDeriv2 D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have hPos12 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero hPos12 (div_ne_zero (hu.ne k) (hu.ne l))
    have hBlockLe : S.projectedUnitValuation (logDeriv2 D (t * (u k / u l))) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
      rw [deriv_of_sq_eq D ht]; exact hom k l
    have det_ratio_mem : ∀ a, S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
      intro a
      rw [swapLabel, q k l]
      exact approx_error_scale_le D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact approx_error_scale_le D S.projectedUnitValuation S.δ0 S.alpha_grade_zero_projection hs (hr i)
        (hr j) hh hBlockLe (det_ratio_mem i) (det_ratio_mem j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hPos12 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := squareStep_coord_bound S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero hPos12 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [deriv_of_sq_eq D hs, deriv_of_sq_eq D ht] at hC
  rw [show halfSymbol D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (halfSymbol D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        halfSymbol D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        halfSymbol D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem level_order_eq_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir) :
    S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  have hNBound := (squareStep_weight_val S hS.2.2.2.2.2.2.2).1
  have hep := compat_level_bound (S := S) hu hNBound hτ
  have ha0 : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    have hA := squareStep_level_bound_closed hS
    rw [max_eq_left hIndexJ, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, hBoundD⟩ := level_dim_bound_closed hS hτ hIndexJ
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := by
    intro x; unfold logDeriv2; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (hBoundD (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 :=
            mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u)
      = S.projectedUnitValuation ((auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u) +
          auxiliaryExpression D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) u - auxiliaryExpression D S.δ0 q0 u))
        (S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem squareStep_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.projectedUnitValuation m ≤ a) : S.projectedUnitValuation z < a ^ 2 := by
  by_cases hZero : z = 0
  · subst hZero; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hZero
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have hPow20 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have hBaseMNeZero : S.projectedUnitValuation m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have hLamBound2 : size2 (S.w d z) ≤ size2 (S.w d 2 * S.w d m ^ 2) := by
    rcases (le_iff_dim_order_nonzero hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := dim_order_mul_pair h2 (pow_ne_zero 2 hm0)
  have hPowBound8 := dim_order_pow_pair hm0 2
  have hs : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hTwoLt : size2 (S.projectedUnitValuation 2) < 0 := by
    have := dim_lt_of_lt_order_zero_both ((Valuation.ne_zero_iff _).mpr hPow20) (S.real2 2)
      (by rw [← Valuation.map_one S.projectedUnitValuation]; exact S.real2 1) hs
    rwa [dim_order_one_pair.1] at this
  have hlm : size2 (S.projectedUnitValuation m) ≤ size2 a := by
    rcases (le_iff_dim_order_nonzero hBaseMNeZero ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := dim_order_pow_pair ha 2
  apply lt_of_dim_lt_nonzero (pow_ne_zero 2 ha)
  rw [hmul.1, hPowBound8.1, S.size d 2, S.size d m, S.size d z] at hLamBound2
  rw [hpa.1]
  push_cast at hLamBound2 ⊢
  linarith

theorem squareStep_dim_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.projectedUnitValuation m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.projectedUnitValuation m ≤ a) : ∃ m, max M N = S.w d m ∧ S.projectedUnitValuation m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem squareStep_order_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.projectedUnitValuation (halfSymbol D (S.δ d) g h) ≤ a)
    (hg : S.projectedUnitValuation (logDeriv2 D g) ≤ a) (hhNonneg2 : S.projectedUnitValuation (logDeriv2 D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.projectedUnitValuation m ≤ a :=
  squareStep_dim_eq S d ⟨_, rfl, hj⟩ (squareStep_dim_eq S d ⟨_, rfl, hg⟩ ⟨_, rfl, hhNonneg2⟩)

theorem approx_correction_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  simp only [quadraticSymbol, halfSymbol, symbol]
  ring

theorem blockVector_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem coord_dim_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir) :
    S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) (permutePairing 2 u) + auxiliaryExpression D (S.δ d) (q d) u) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hTwoPow : S.w d 2 < 1 := by
    have h : S.projectedUnitValuation (2 : F) < S.projectedUnitValuation 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using squareStep_dir_val S h d
  have hLocal34 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) (hS.2.2.2.2.1 d)
  have hLow3 := level_dim_bound_closed hS hτ hIndexJ
  have ha : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.projectedUnitValuation (logDeriv2 D z) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ∧
        S.projectedUnitValuation (halfSymbol D (S.δ d) z z') ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have hSqrtLe4 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hSq : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((hLow3.2 s t hSqrtLe4 hSq i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact hLow3.1 i j
      · rw [neg_one_mul, blockVector_neg_eq]; exact hLow3.1 i j
  have hAtomCount2 : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.projectedUnitValuation m ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) :=
    fun z z' hz hz' => squareStep_order_eq S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have RealAlgebraicTransfer : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have boundedStrip : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have pairwiseOrderBounds : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have inWidth : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at RealAlgebraicTransfer
  rw [← hg] at boundedStrip pairwiseOrderBounds
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y RealAlgebraicTransfer RealAlgebraicTransfer).1
  have hg0 := (hR g g boundedStrip boundedStrip).1
  have hDiagAux := (hR _ _ pairwiseOrderBounds pairwiseOrderBounds).1
  have hm0 := (hR _ _ inWidth inWidth).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have hFrame7 : auxiliaryExpression D δ Q (permutePairing 2 u) = quadraticSymbol D δ Q (y * -g) g := by
    rw [approx_correction_identity]
    show quadraticSymbol D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have hFrame8 : auxiliaryExpression D δ Q u = quadraticSymbol D δ Q x y := by rw [hx, hy]; rfl
  have s1 : quadraticSymbol D δ Q ((-1) * g) g = quadraticSymbol D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : quadraticSymbol D δ Q (x * g) y = quadraticSymbol D δ Q ((-1) * (-1)) y := by rw [hxg]
  have hFrame6 : quadraticSymbol D δ Q y g = quadraticSymbol D δ Q g y := approx_correction_identity D δ Q y g
  have key : auxiliaryExpression D δ Q (permutePairing 2 u) + auxiliaryExpression D δ Q u =
      (quadraticSymbol D δ Q (y * -g) g - quadraticSymbol D δ Q y g - quadraticSymbol D δ Q (-g) g) +
      (quadraticSymbol D δ Q ((-1) * g) g - quadraticSymbol D δ Q (-1) g - quadraticSymbol D δ Q g g) +
      (quadraticSymbol D δ Q (-1) g - logDeriv2 D g ^ 2) + (quadraticSymbol D δ Q g g - logDeriv2 D g ^ 2) +
      -(quadraticSymbol D δ Q (x * g) y - quadraticSymbol D δ Q x y - quadraticSymbol D δ Q g y) +
      (quadraticSymbol D δ Q ((-1) * (-1)) y - quadraticSymbol D δ Q (-1) y - quadraticSymbol D δ Q (-1) y) +
      (quadraticSymbol D δ Q (-1) y - logDeriv2 D y ^ 2) + (quadraticSymbol D δ Q (-1) y - logDeriv2 D y ^ 2) +
      2 * logDeriv2 D g ^ 2 + 2 * logDeriv2 D y ^ 2 := by
    linear_combination hFrame7 + hFrame8 + hFrame6 - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.projectedUnitValuation m ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) => squareStep_dim_bound S d ha hz hm
  have hScaledSquareBound : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.projectedUnitValuation m ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) →
      S.projectedUnitValuation z < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have pow_le_two_pow_cube : ∀ z : F, S.projectedUnitValuation (logDeriv2 D z) ≤ S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) →
      S.projectedUnitValuation (2 * logDeriv2 D z ^ 2) < S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have exists_primitive_elem := (hR g g boundedStrip boundedStrip).2.1
  have hDiagY := (hR y y RealAlgebraicTransfer RealAlgebraicTransfer).2.1
  have hKPow := hScaledSquareBound (hLocal34 y g (-g) hy0 hg0 hDiagAux).1
    (squareStep_dim_eq S d (hAtomCount2 y g RealAlgebraicTransfer boundedStrip) (hAtomCount2 _ g pairwiseOrderBounds boundedStrip))
  have E2 := hScaledSquareBound (hLocal34 (-1) g g hm0 hg0 hg0).1
    (squareStep_dim_eq S d (hAtomCount2 _ g inWidth boundedStrip) (hAtomCount2 g g boundedStrip boundedStrip))
  have GeometricPointStabilizers := tr (hLocal34 g g g hg0 hg0 hg0).2.1 exists_primitive_elem
  have hEAux7 := tr (hLocal34 g g g hg0 hg0 hg0).2.2.1 exists_primitive_elem
  have hFamilyEq := hScaledSquareBound (hLocal34 x y g hx0 hy0 hg0).1
    (squareStep_dim_eq S d (hAtomCount2 x y Rx RealAlgebraicTransfer) (hAtomCount2 g y boundedStrip RealAlgebraicTransfer))
  rw [← Valuation.map_neg] at hFamilyEq
  have E6 := hScaledSquareBound (hLocal34 (-1) y (-1) hm0 hy0 hm0).1
    (squareStep_dim_eq S d (hAtomCount2 _ y inWidth RealAlgebraicTransfer) (hAtomCount2 _ y inWidth RealAlgebraicTransfer))
  have E7 := tr (hLocal34 y y y hy0 hy0 hy0).2.1 hDiagY
  have E8 := pow_le_two_pow_cube g exists_primitive_elem
  have MobiusRelationOfAdapted := pow_le_two_pow_cube y hDiagY
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ hKPow E2) GeometricPointStabilizers) hEAux7) hFamilyEq) E6)
    E7) E7) E8) MobiusRelationOfAdapted

theorem approx_correction_val {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (hhNonneg2 : h ≠ 0) :
    h ^ 2 * quadraticSymbol D δ q g h =
      (h * halfSymbol D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * logDeriv2 D g ^ 2 + h * logDeriv2 D g * D h := by
  unfold quadraticSymbol
  simp only [logDeriv2]
  field_simp

theorem squareStep_encoded_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y z : F} (hz : S.projectedUnitValuation z = 1) (hy : y ≠ 0)
    (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : S.w d x < S.w d y * S.w d z := by
  have hZero : z ≠ 0 := by rintro rfl; simp at hz
  have hyStep : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hZAux2 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hZero
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero hyStep hZAux2)
  apply lt_of_dim_lt_nonzero (mul_ne_zero hyStep hZAux2)
  rw [(dim_order_mul_pair hyStep hZAux2).1, S.size d x, S.size d y, S.size d z, hz, dim_order_one_pair.1,
    add_zero]
  exact dim_lt_of_lt_order_zero_both ((Valuation.ne_zero_iff _).mpr hx) (S.real2 x) (S.real2 y) h

theorem val_div_two_le {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem step_sum_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 2 u) < f670928 D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        logDeriv2 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  obtain ⟨hNBound, hNBound2⟩ := squareStep_weight_val S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hLt03 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, hTauAddOneSpec⟩ := encoded_order_bound_closed hS hτ d hd
  have hDiff := hS.2.2.2.2.1 d
  have hLocal34 := hS.1.1.2.1
  obtain ⟨-, hLow3⟩ := level_dim_bound_closed hS hτ hIndexJ
  have hENonneg := level_order_eq_closed hS hτ hIndexJ d
  have hF0 := coord_dim_bound_closed hS hτ hIndexJ d
  have ha0 : logDeriv2 D (u 1 / u 3) ≠ 0 := hτ.1
  have hTauNonneg : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hValTwo2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hTwoBound6 : S.w d (2 : F) < 1 := by
    have := squareStep_dir_val S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hNonneg6 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero hLt03 h1
  have hnA : 0 < n746359 S.projectedUnitValuation u := by
    rw [← hNBound 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have hBaseSumRatioSmall : S.projectedUnitValuation ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, hNBound 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have hSumRatioSmall : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := squareStep_dir_val S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have hValOneAddB : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, hNBound2 d 2, hNBound2 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have hGauge : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hNBound2 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hBlockInv : logDeriv2 D (-u 3 / u 1) = -logDeriv2 D (u 1 / u 3) := by
    rw [logDeriv_inv_mul D (neg_ne_zero.mpr h3) h1, logDeriv_inv_mul D h1 h3]
    unfold logDeriv2
    rw [map_neg, neg_div_neg_eq]
    ring
  have hDBound6 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * logDeriv2 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold logDeriv2
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hTwoLe11 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hNBound2 d 2, hNBound2 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hDerivVal3 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [hDBound6, Valuation.map_neg, map_mul, hTwoLe11, one_mul, hTauAddOneSpec]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have hSigmaCube : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hHeightBound3 : auxiliaryExpression D (S.δ d) (q d) (permutePairing 2 u) =
      quadraticSymbol D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show permutePairing 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [auxiliaryExpression, Function.comp_apply, hσ1, hσ2, hSigmaCube]
  have hBaseHeightLtSq : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) (permutePairing 2 u)) <
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : auxiliaryExpression D (S.δ d) (q d) (permutePairing 2 u) =
        (auxiliaryExpression D (S.δ d) (q d) (permutePairing 2 u) + auxiliaryExpression D (S.δ d) (q d) u) -
            auxiliaryExpression D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 hENonneg)
  have hJ3 : S.projectedUnitValuation (halfSymbol D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) := by
    have := (hLow3 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have hFourthLe := (hLocal34 K F D u hu (S.w d) (S.δ d) (q d) hTwoBound6 (S.ap d) hDiff (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 hNonneg6 one_ne_zero).2.2.2 hSumRatioSmall.le hValOneAddB
  have hBaseProductFormula := approx_correction_val D (S.δ d) (q d) hg0 hNonneg6
  have hLogDeriv : (u 0 + u 3) / u 1 * logDeriv2 D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold logDeriv2; field_simp
  rw [hBlockInv] at hFourthLe hBaseProductFormula
  set b := (u 0 + u 3) / u 1 with hbDef
  set g := -u 3 / u 1 with hgDef
  set a := logDeriv2 D (u 1 / u 3) with hA6
  set E := (1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) g (1 + b) - b ^ 2 * quadraticSymbol D (S.δ d) (q d) g b -
    b * -a * (logDeriv2 D b - -a) with hEEq
  have key : (b * halfSymbol D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [hEEq]
    linear_combination (-1 : F) * hBaseProductFormula + a * hLogDeriv
  rw [key]
  have hT : ∀ x, S.projectedUnitValuation x < S.projectedUnitValuation (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := squareStep_encoded_bound S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hTauNonneg)
  have hBaseBlockNeZero : 0 < S.projectedUnitValuation a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, hValOneAddB, one_pow, one_mul, ← hHeightBound3]
    exact hT _ hBaseHeightLtSq
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at hFourthLe
    refine lt_of_le_of_lt hFourthLe ?_
    rcases max_choice (S.w d (halfSymbol D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (val_div_two_le S.projectedUnitValuation hValTwo2 ha0 hJ3)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (val_div_two_le S.projectedUnitValuation hValTwo2 ha0 le_rfl)
  have hEstimate13 : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hBaseBlockNeZero 2) hBaseSumRatioSmall
  have zilber_pink_of_orthogonal_to_both : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, hGauge, one_pow, div_one, hDerivVal3]
    have hq : S.w d (q d g) ≤ 1 := by
      have := hDiff.bound g; rwa [hGauge, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have all_statements_of_orthogonal_to_both : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact hDiff.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hBaseBlockNeZero 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le hBaseSumRatioSmall two_ne_zero
  have both_finiteness_of_orthogonality : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, hDerivVal3]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) hSumRatioSmall
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) hEstimate13) zilber_pink_of_orthogonal_to_both)
        all_statements_of_orthogonal_to_both) both_finiteness_of_orthogonality

end final_contradiction


theorem step_final_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 2 u) < f670928 D (S.w d) u) :
    S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * scaledPairSumHalfSymbol D (S.δ d) (permutePairing 2 u)) := by
  obtain ⟨hτ1, hTauAddOneSpec⟩ := final_contradiction.encoded_order_bound_closed hS hτ d hd
  have hMainBound := final_contradiction.step_sum_bound_closed hS hτ hIndexJ d hd
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  obtain ⟨-, hNBound2⟩ := squareStep_weight_val S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hNonneg6 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have hLt03 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have hSigma : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hSigmaCube : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * scaledPairSumHalfSymbol D (S.δ d) (permutePairing 2 u) =
      (u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show permutePairing 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [scaledPairSumHalfSymbol, Function.comp_apply, hSigma, hσ1, hSigmaCube]
    field_simp
  have hVal13 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, hNBound2 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hTwoLe11 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hNBound2 d 2, hNBound2 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hDBound6 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * logDeriv2 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold logDeriv2
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hDerivVal3 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by
    rw [hDBound6, Valuation.map_neg, map_mul, hTwoLe11, one_mul, hTauAddOneSpec]
  have ha0 : logDeriv2 D (u 1 / u 3) ≠ 0 := hτ.1
  have hTauNonneg : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hTauNonneg
  have hT : S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have hDerivRatioLt : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [hDerivVal3, sq, mul_assoc, mul_comm (S.w d (logDeriv2 D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (logDeriv2 D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (logDeriv2 D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (logDeriv2 D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, hTwoLe⟩ := final_contradiction.approx_error_div_le D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV hNonneg6
  rw [neg_one_mul, ← neg_div] at hB1
  have hJLe : S.w d (halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (logDeriv2 D ((u 0 + u 3) / u 1)) := by
    have e : halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - halfSymbol D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + halfSymbol D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 hTwoLe)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ hDerivRatioLt
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          halfSymbol D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (logDeriv2 D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold logDeriv2
          rw [← map_mul]
          congr 1
          field_simp [hLt03]
  have hsq : S.w d (((u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have hValDerivProduct : S.w d (logDeriv2 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, hDerivVal3, mul_pow, sq, sq]; ac_rfl
    rw [← hValDerivProduct] at hMainBound ⊢
    exact Valuation.map_eq_of_sub_lt _ hMainBound
  have hRoot5 : S.w d ((u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * halfSymbol D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, hVal13, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq hRoot5.symm), hRoot5]

theorem final_contradiction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ)
    (hIndexJ : approxDefect D S.projectedUnitValuation S.δ0 u ≤ f670928 D S.projectedUnitValuation u) (d : S.Dir)
    (hd : o153732 D (S.w d) (permutePairing 2 u) < f670928 D (S.w d) u) :
    directionalRadiusOrder u S d ≤ 14 * secondaryOrder (f670928 D (S.w d) u) + 56 * parameterOrderBound S τ d := by
  have hL := hS.1
  have hu : DiophantineExamples.NondegenerateSolution D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have hDataZ := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := coord_bound_of_step_closed hS hτ d
  have hKey5 := step_final_bound_closed hS hτ hIndexJ d hd
  obtain ⟨ha0, hTauAux, hTauNonneg, hτ1⟩ := hτ
  obtain ⟨hNBound, hNBound2⟩ := squareStep_weight_val S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hTwoPow : S.w d 2 < 1 := by
    have h : S.projectedUnitValuation (2 : F) < S.projectedUnitValuation 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using squareStep_dir_val S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) (hF d)
  have hu' := compat_sum_bound hu (Equiv.swap 1 3)
  have hLocalEstimate := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) hTwoPow (S.ap d) (hF d)
  have hSwapAux2 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => hNBound2 d _
  have hMaxSwap2 : n746359 (S.w d) (u ∘ Equiv.swap 1 3) = n746359 (S.w d) u := by
    rw [maxVal_of_const _ _ _ hSwapAux2, maxVal_of_const _ _ _ (hNBound2 d)]
  have hep := coords_val_diff_le D (S.w d) u (Equiv.swap 1 3) hMaxSwap2
  have hFine : permutePairing 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [hFine] at hd hKey5
  have hRadius : pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact hLocalEstimate.2.2 (by rw [hep]; exact hd)
  have hSigma : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hSigmaCube : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hApproxDist : LocalConfiguration D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, hSigma, hσ1]
      exact squareStep_dir_val S (by rw [hNBound 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, hSigma, hσ1, hSigmaCube]
      exact squareStep_dir_val S (by rw [hNBound 1]; exact hO 0 3) d
  have hjs : symbolOrMinorSize D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * scaledPairSumHalfSymbol D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold DiophantineExamples.symbolOrMinorSize
    rw [if_pos hApproxDist, maxVal_of_const _ _ _ hSwapAux2, map_mul, map_pow, map_prod]
    simp only [hSwapAux2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, hNBound2 d 1, mul_pow, mul_right_comm, ← pow_add]
  have hFourK : pairMaxRatio (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold pairMaxRatio
    rw [maxVal_of_const _ _ _ hSwapAux2]
    simp only [hSwapAux2, max_self, min_self]
    exact div_self hN
  have hReduction30 : ∀ E, E ≤ f670928 D (S.w d) u →
      E ^ 6 * (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ pairingGrowth D (S.w d) (S.δ d) u := by
    intro E hE
    rw [hRadius]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [hFourK, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' hKey5 56)
  have hPos10 := compat_level_bound hu hNBound ⟨ha0, hTauAux, hTauNonneg, hτ1⟩
  have hRadiusNonneg : pairingGrowth D S.projectedUnitValuation S.δ0 u = f670928 D S.projectedUnitValuation u ^ 14 := by
    unfold DiophantineExamples.pairingGrowth; rw [dif_neg hDataZ]; exact congrArg (· ^ 14) (max_eq_left hIndexJ)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have hBaseBlockNeZero : S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hDimTotalBaseEq : size2 (pairingGrowth D (S.w d) (S.δ d) u) = 98 * size2 (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) := by
    rw [hcont, hRadiusNonneg, hPos10, ← pow_mul, (dim_order_pow_pair hBaseBlockNeZero _).1]
    norm_num
  have hTotalNeZero : pairingGrowth D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have hAuxNeZero : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have hTauNeZero2 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hTauNonneg; exact zero_ne_one hTauNonneg
  have hwa : S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hAuxNeZero
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hTauNeZero2
  have hDimBlockBaseEq : size2 (S.w d (logDeriv2 D (u 1 / u 3))) = size2 (S.projectedUnitValuation (logDeriv2 D (u 1 /
      u 3))) := S.size d _
  have hDimZero : size2 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact dim_order_one_pair.1
  have hTauDimEqZero : size2 (S.w d τ) = 0 := by rw [S.size, hTauNonneg]; exact dim_order_one_pair.1
  show secondaryOrder (pairingGrowth D (S.w d) (S.δ d) u) ≤ _
  unfold parameterOrderBound
  by_cases ht : 0 ≤ secondaryOrder (S.w d τ)
  · have hE : S.w d (logDeriv2 D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← coords_val_sum_le D (S.w d) u _ hN (hNBound2 d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := hReduction30 _ hE
    have hMapNeZero3 : (S.w d (logDeriv2 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := dim_order_mul_pair (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := dim_order_pow_pair (pow_ne_zero 7 hwa) 6
    have p2 := dim_order_pow_pair hwa 7
    have hStep16 := dim_order_pow_pair (mul_ne_zero hwa hw1) 56
    have rho_inv_mul_rho := dim_order_mul_pair hwa hw1
    have hDimProductEq : size2 ((S.w d (logDeriv2 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = size2 (pairingGrowth D (S.w d) (S.δ d) u) := by
      rw [hDimTotalBaseEq, hm.1, p1.1, p2.1, hStep16.1, rho_inv_mul_rho.1, hDimZero, hDimBlockBaseEq]; push_cast; ring
    have reduction_main2 := order_ge_of_dim_eq_le hMapNeZero3 hTotalNeZero hDimProductEq hC
    rw [hm.2, p1.2, p2.2, hStep16.2, rho_inv_mul_rho.2] at reduction_main2
    push_cast at reduction_main2
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (le_iff_dim_order_nonzero one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [hTauDimEqZero, dim_order_one_pair.1], by rw [dim_order_one_pair.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, dim_order_one_pair.2] at ht
      exact lt_irrefl _ ht
    have hValShift : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (logDeriv2 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) := by
      rw [squareStep_shift_val S (y := τ ^ 2 * logDeriv2 D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, hTauNonneg, one_pow, one_mul]
      exact hTauAux
    have hE : (S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← hc, ← coords_val_sum_le D (S.w d) u _ hN (hNBound2 d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => DiophantineExamples.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := hReduction30 _ hE
    rw [hValShift] at hC
    have hx : S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have hMapNeZero3 : ((S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := dim_order_mul_pair (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := dim_order_pow_pair (pow_ne_zero 7 hx) 6
    have p2 := dim_order_pow_pair hx 7
    have hStep16 := dim_order_pow_pair (mul_ne_zero hwa hwt) 56
    have rho_inv_mul_rho := dim_order_mul_pair hwa hwt
    have hBound2_2 := dim_order_mul_pair (pow_ne_zero 2 hwt) hwa
    have hSucc := dim_order_pow_pair hwt 2
    have hDimProductEq : size2 (((S.w d τ ^ 2 * S.w d (logDeriv2 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (logDeriv2 D (u 1 / u 3)) * S.w d τ) ^ 56) = size2 (pairingGrowth D (S.w d) (S.δ d) u) := by
      rw [hDimTotalBaseEq, hm.1, p1.1, p2.1, hStep16.1, rho_inv_mul_rho.1, hBound2_2.1, hSucc.1, hTauDimEqZero,
          hDimBlockBaseEq]; push_cast; ring
    have reduction_main2 := order_ge_of_dim_eq_le hMapNeZero3 hTotalNeZero hDimProductEq hC
    rw [hm.2, p1.2, p2.2, hStep16.2, rho_inv_mul_rho.2, hBound2_2.2, hSucc.2] at reduction_main2
    push_cast at reduction_main2
    omega

theorem lt_of_dim_lt_both_ne {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a < size2 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem le_of_dim_eq_order_ge {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b)
    (h2 : secondaryOrder b ≤ secondaryOrder a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem dim_order_one_rfl : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  constructor <;> rfl

theorem squareStep_order_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (h :
        S.projectedUnitValuation x < S.projectedUnitValuation y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.projectedUnitValuation x ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hx
  have hyAux15 : S.projectedUnitValuation y ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hy
  apply lt_of_dim_lt_both_ne ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (lt_of_dim_lt_both_ne hyAux15 h0x hlt).le)
  · exact absurd h (not_lt.mpr (le_of_dim_eq_order_ge hyAux15 h0x heq (by rw [S.real2, S.real2])))

theorem val_eq_of_val_add_lt {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem logDeriv_mul_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem blockVector_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (hWitness : ∀ k, w (v k) = U)
    (a b : Fin 4) : ArithmeticCore.DiophantineExamples.pp D w v a b = w (logDeriv2 D (v a / v b)) ^ 7 := by
  have hN : n746359 w v = U := by
    unfold n746359
    simp only [hWitness]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [hN, map_mul, map_mul, map_pow, hWitness, hWitness, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem pair_order_bound_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationSystem 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : MatchedCorrectionHypotheses u S q0 q) {τ : F} (hτ : stepCompatibility u S τ) (d : S.Dir) (i : Fin 3)
    (hd : o153732 D (S.w d) (permutePairing i u) < f670928 D (S.w d) u) :
    0 < parameterOrderBound S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [parameterOrderBound, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hNonneg, hR, hTauNonneg, hτ1⟩ := hτ
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  set projectedUnitValuation := S.projectedUnitValuation with hw0
  set w := S.w d with hw
  set A := logDeriv2 D (u 1 / u 3) with hADef
  set B := logDeriv2 D (u 2 / u 3) with hBDef
  set C := logDeriv2 D (u 0 / u 3) with hCEq
  have hN : ∀ i, projectedUnitValuation (u i + u 3) < projectedUnitValuation (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => projectedUnitValuation (u i)
    have h3 : projectedUnitValuation (u 3) = projectedUnitValuation (u k) := val_eq_of_val_add_lt projectedUnitValuation (by
      have := hO 3 k
      rwa [n746359, hk] at this)
    intro i
    have := hO i 3
    rwa [n746359, hk, ← h3] at this
  have hUAux3 : ∀ i, w (u i) = w (u 3) := fun i =>
    val_eq_of_val_add_lt w (squareStep_order_nonneg S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (hNonzero 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have hNondeg4 : ∀ i, D (u i) = logDeriv2 D (u i) * u i := fun i => by
      unfold logDeriv2
      rw [div_mul_cancel₀ _ (hNonzero i)]
    rw [hADef, hBDef, hCEq, logDeriv_mul_nonzero D (hNonzero 0) (hNonzero 3),
      logDeriv_mul_nonzero D (hNonzero 1) (hNonzero 3), logDeriv_mul_nonzero D (hNonzero 2) (hNonzero 3)]
    linear_combination hD - hNondeg4 0 - hNondeg4 1 - hNondeg4 2 - hNondeg4 3 - logDeriv2 D (u 3) * hsum
  have hα : projectedUnitValuation A ≠ 0 := projectedUnitValuation.ne_zero_iff.mpr hNonneg
  have hτ2 : projectedUnitValuation (τ ^ 2 * A) = projectedUnitValuation A := by rw [map_mul, map_pow, hTauNonneg, one_pow, one_mul]
  have hB0 : projectedUnitValuation B = projectedUnitValuation A := by
    rw [← hτ2]
    exact projectedUnitValuation.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, projectedUnitValuation ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (projectedUnitValuation.ne_zero_iff.mpr (hNonzero 3)))).mpr (hN i)
  have hSBound : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [hNonzero 3]
    linear_combination -hrel
  have hUpper : ∀ i X β, projectedUnitValuation X ≤ β → β ≠ 0 → projectedUnitValuation ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc projectedUnitValuation ((u i + u 3) / u 3) * projectedUnitValuation X ≤ projectedUnitValuation ((u i +
        u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have hSumStrictBound : ∀ β, projectedUnitValuation A ≤ β → projectedUnitValuation C ≤ β → projectedUnitValuation (A + B + C) < β := by
    intro β hABeta hCBeta
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα hABeta
    rw [hSBound]
    refine lt_of_le_of_lt (projectedUnitValuation.map_add _ _) (max_lt (lt_of_le_of_lt (projectedUnitValuation.map_add _ _)
      (max_lt (hUpper 0 C β hCBeta hβ) (hUpper 1 A β hABeta hβ))) (hUpper 2 B β (hB0 ▸ hABeta) hβ))
  have hCNonneg : projectedUnitValuation C ≤ projectedUnitValuation A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hSumStrictBound (projectedUnitValuation C) hlt.le le_rfl
    have h2 : projectedUnitValuation (A + B) < projectedUnitValuation C :=
      lt_of_le_of_lt (projectedUnitValuation.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (projectedUnitValuation.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have hCAuxBound : projectedUnitValuation (C + (1 + τ ^ 2) * A) < projectedUnitValuation A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (projectedUnitValuation.map_sub _ _) (max_lt (hSumStrictBound _ le_rfl hCNonneg) hR)
  have hDiffAt : w τ = 1 := by
    have hTauNeZero2 : τ ≠ 0 := by
      rintro rfl
      simp at hTauNonneg
    apply le_antisymm
    · exact le_of_dim_eq_order_ge (w.ne_zero_iff.mpr hTauNeZero2) one_ne_zero
        (by rw [hw, S.size, hTauNonneg]) (by rw [dim_order_one_rfl.2]; omega)
    · exact le_of_dim_eq_order_ge one_ne_zero (w.ne_zero_iff.mpr hTauNeZero2)
        (by rw [hw, S.size, hTauNonneg]) (by rw [dim_order_one_rfl.2]; omega)
  have hwTauAddOne : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [hDiffAt, map_one, max_self]
    · exact le_of_dim_eq_order_ge one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [dim_order_one_rfl.2]; omega)
  have hTwoPow : w 2 < 1 := by
    have h := squareStep_order_nonneg S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, hwTauAddOne, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, hDiffAt, mul_one, h4]
    exact hTwoPow
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr hNonneg
  have hBAux : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, hDiffAt, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact squareStep_order_nonneg S d hR)
  have hCProp : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact squareStep_order_nonneg S d hCAuxBound)
  have hΔ : ∀ i, w (logDeriv2 D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact hCProp.le
    · exact le_rfl
    · exact hBAux.le
    · simp [logDeriv2, div_self (hNonzero 3)]
  have imported_bound_spec : ∀ a b, w (logDeriv2 D (u a / u b)) ≤ w A := by
    intro a b
    have h6 : logDeriv2 D (u a / u b) = logDeriv2 D (u a / u 3) - logDeriv2 D (u b / u 3) := by
      rw [logDeriv_mul_nonzero D (hNonzero a) (hNonzero b), logDeriv_mul_nonzero D (hNonzero a) (hNonzero 3),
        logDeriv_mul_nonzero D (hNonzero b) (hNonzero 3)]
      ring
    rw [h6]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : ArithmeticCore.DiophantineExamples.f670928 D w u ≤ w A ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [blockVector_val_eq D w u hU hUAux3]
    exact pow_le_pow_left' (imported_bound_spec _ _) 7
  have hFine : ∀ k, w (permutePairing i u k) = w (u 3) := fun k => hUAux3 _
  have hnn : w A ^ 7 ≤ ArithmeticCore.DiophantineExamples.o153732 D w (permutePairing i u) := by
    unfold ArithmeticCore.DiophantineExamples.o153732
    rw [blockVector_val_eq D w (permutePairing i u) hU hFine, blockVector_val_eq D w (permutePairing i u) hU hFine]
    simp only [permutePairing, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have e3 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, e3]
      exact le_max_of_le_right (pow_le_pow_left' hBAux.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have e3 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, e3]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' hCProp.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem order_dim_one : secondaryOrder (1 : Γ) = 0 ∧ size2 (1 : Γ) = 0 := by
  constructor <;> simp [secondaryOrder, size2] <;> rfl

theorem le_iff_order_ge_of_dim_eq_ne {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') :
    γ ≤ γ' ↔ secondaryOrder γ' ≤ secondaryOrder γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem squareStep_level_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (τ : F) (hτ : S.projectedUnitValuation τ = 1) (hτ1 :
        S.projectedUnitValuation (τ + 1) = 1) (d : S.Dir) :
    (0 < secondaryOrder (S.w d τ) → secondaryOrder (S.w d (τ + 1)) = 0) ∧
    (secondaryOrder (S.w d τ) < 0 → secondaryOrder (S.w d (τ + 1)) = secondaryOrder (S.w d τ)) ∧
    (secondaryOrder (S.w d τ) = 0 → 0 ≤ secondaryOrder (S.w d (τ + 1))) := by
  obtain ⟨one_le_I_one, -⟩ := order_dim_one
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have relativeMass : size2 (S.w d τ) = size2 1 := by rw [S.size, hτ]
  have l1 : size2 (S.w d (τ + 1)) = size2 1 := by rw [S.size, hτ1]
  have c0 := le_iff_order_ge_of_dim_eq_ne a0 one_ne_zero relativeMass
  have hCNeZero := le_iff_order_ge_of_dim_eq_ne one_ne_zero a0 relativeMass.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, one_le_I_one]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (hCNeZero.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (le_iff_order_ge_of_dim_eq_ne a1 one_ne_zero l1).1 hle
    omega

theorem squareStep_level_succ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a τ : F) (hτ : S.projectedUnitValuation τ = 1) (hτ1 :
        S.projectedUnitValuation (τ + 1) = 1) (d : S.Dir) :
    98 * (secondaryOrder (S.w d a) + 2 * min 0 (secondaryOrder (S.w d τ))) + 56 * parameterOrderBound S τ d =
        98 * secondaryOrder (S.w d a) + 56 * secondaryOrder (S.w d τ) + 56 * secondaryOrder (S.w d (τ + 1)) -
          28 * max 0 (-secondaryOrder (S.w d τ)) ∧
      parameterOrderBound S τ d = secondaryOrder (S.w d τ) + secondaryOrder (S.w d (τ + 1)) + 3 * max 0 (-secondaryOrder (S.w d τ)) ∧
      0 ≤ parameterOrderBound S τ d := by
  obtain ⟨h1, h2, h3⟩ := squareStep_level_eq S τ hτ hτ1 d
  simp only [parameterOrderBound]
  omega

theorem squareStep_level_pred {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a τ : F) (hτ : S.projectedUnitValuation τ = 1) (hτ1 :
        S.projectedUnitValuation (τ + 1) = 1) :
    (Function.support fun d => 98 * (secondaryOrder (S.w d a) + 2 * min 0 (secondaryOrder (S.w d τ))) + 56 *
        parameterOrderBound S τ d).Finite ∧
    ∑ᶠ d, (98 * (secondaryOrder (S.w d a) + 2 * min 0 (secondaryOrder (S.w d τ))) + 56 * parameterOrderBound S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (secondaryOrder (S.w d a) + 2 * min 0 (secondaryOrder (S.w d τ))) + 56 * parameterOrderBound S τ d) = 0 →
      ∀ d, parameterOrderBound S τ d = 0) := by
  have hT : ({d | secondaryOrder (S.w d a) ≠ 0} ∪ {d | secondaryOrder (S.w d τ) ≠ 0} ∪
      {d | secondaryOrder (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := squareStep_level_succ S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → secondaryOrder (S.w d a) = 0 ∧ secondaryOrder (S.w d τ) = 0 ∧
      secondaryOrder (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, secondaryOrder (S.w d a) = 0 → secondaryOrder (S.w d τ) = 0 →
      secondaryOrder (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, e3⟩ := out d hn
    exact hd (hg d e1 e2 e3)
  have haStep : ∑ d ∈ hT.toFinset, secondaryOrder (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, secondaryOrder (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have exists_lower_trdeg_of_box_bound : ∑ d ∈ hT.toFinset, secondaryOrder (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-secondaryOrder (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (secondaryOrder (S.w d a) + 2 * min 0 (secondaryOrder (S.w d τ))) + 56 * parameterOrderBound S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-secondaryOrder (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, haStep, st, exists_lower_trdeg_of_box_bound]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, parameterOrderBound S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-secondaryOrder (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, exists_lower_trdeg_of_box_bound]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, e3⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, parameterOrderBound S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, e3⟩ := out d hd
      have := key d
      omega

end square_step_obstruction

theorem square_step_obstruction : LocalToSmallPairSumsCase := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF hSetAux hDataZ hO
  have hS : square_step_obstruction.MatchedCorrectionHypotheses u S q0 q := ⟨hL, hu, hB, hF0, hF, hSetAux, hDataZ, hO⟩
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hA := square_step_obstruction.squareStep_level_bound_closed hS
  obtain ⟨hP, X, hX, hn⟩ := square_step_obstruction.exists_square_step_closed D u S.projectedUnitValuation
      S.δ0 q0 hL hu h2 S.alpha_grade_zero_projection hF0 hO
  have hC := square_step_obstruction.square_step_exists_closed D u S.projectedUnitValuation S.δ0 q0 hL hu h2
      S.alpha_grade_zero_projection hF0 hO
  obtain ⟨hIndexJ, hH⟩ := square_step_obstruction.val_combined_pow_seven_bound S.projectedUnitValuation _ X _ _ _ _ hP hX hn hC hA
  have hτ := square_step_obstruction.level_bound_of_compat_closed hS X hX hH
  obtain ⟨hfin, hsum, hZeroTerm⟩ := square_step_obstruction.squareStep_level_pred S (logDeriv2 D (u 1 / u 3))
      (X / logDeriv2 D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have hkReal : ∀ d, 0 ≤ square_step_obstruction.parameterOrderBound S (X / logDeriv2 D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have hFactor : ∀ d, directionalRadiusOrder u S d ≤ 98 * (secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) +
      2 * min 0 (secondaryOrder (S.w d (X / logDeriv2 D (u 1 / u 3))))) +
      56 * square_step_obstruction.parameterOrderBound S (X / logDeriv2 D (u 1 / u 3)) d := by
    intro d
    have e := square_step_obstruction.coord_bound_of_step_closed hS hτ d
    have k := hkReal d
    by_cases hz : HasSubmaximalPairing D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := square_step_obstruction.level_upper_bound_closed hS hτ hIndexJ d hi
        omega
      · have := square_step_obstruction.step_dim_bound_closed hS hτ hIndexJ d hi
        omega
      · have := square_step_obstruction.final_contradiction hS hτ hIndexJ d hi
        omega
    · have := square_step_obstruction.order_bound_of_step_closed hS hIndexJ d hz
      omega
  refine ⟨⟨_, hfin, hFactor, hsum⟩, fun hFlat3 d hz => ?_⟩
  have hfNeZero2 : ∀ d, 0 ≤ 98 * (secondaryOrder (S.w d (logDeriv2 D (u 1 / u 3))) +
      2 * min 0 (secondaryOrder (S.w d (X / logDeriv2 D (u 1 / u 3))))) +
      56 * square_step_obstruction.parameterOrderBound S (X / logDeriv2 D (u 1 / u 3)) d :=
    fun d => (hFlat3 d) ▸ hFactor d
  have h0 := hZeroTerm (le_antisymm hsum (finsum_nonneg hfNeZero2)) d
  obtain ⟨i, hi⟩ := hz
  have := square_step_obstruction.pair_order_bound_closed hS hτ d i hi
  omega

end ArithmeticCore.DiophantineExamples
