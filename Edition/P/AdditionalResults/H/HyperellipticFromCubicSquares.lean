/- Reading edition
Deduces height bounds for hyperelliptic equations y² = f(x) with monic squarefree integral
f from the twisted cubic square bound, via an explicit computable constant involving tower
degree growth.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements
public import P.Consequences.P.PrimeSupportUnderFieldExtension
public import P.Consequences.S.SplittingFieldDiscriminantBounds
public import P.Consequences.B.BoundedPowerClassRepresentatives
public import P.Consequences.D.DiscriminantBoundViaGenerator

@[expose] public section

namespace ReciprocalBoundConsequences

open StatementData ArithmeticResults Polynomial

def hyperellipticConst (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem hyperellipticConst_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    hyperellipticConst c d k ≤ hyperellipticConst c' d k := by
  unfold hyperellipticConst
  gcongr with j
  exact h j

private theorem sum_range_eq_nat_rec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem hyperellipticConst_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (hyperellipticConst c) := by
  have hPolyBound4 : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have hStep17 : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) hStep17
  show Computable fun p : ℕ × ℕ => hyperellipticConst c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) hPolyBound4.to_comp).of_eq fun p => ?_
  simp only [hyperellipticConst, sum_range_eq_nat_rec]

section Proof

open NumberField IsDedekindDomain Module ArithmeticResults.DiscriminantHeightBounds2

private theorem hyperellipticConst_cast (c : ℕ → ℕ) (d k : ℕ) :
    (hyperellipticConst c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * towerConst2 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [hyperellipticConst, towerConst2]
  push_cast
  ring

theorem hyperelliptic_family_of_cubic_square {c : ℕ → ℕ} (hc : cubicSquareFamily c) :
    hyperellipticFamily (hyperellipticConst c) := by
  classical
  intro d k hk F _ _ hd f hfm hfNeZero hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := coefficientHeightSum f with hHDef
  set Q := 1 + H + Real.log |(discr F : ℝ)| + normalizedLogNormSum S with hQDef
  set coeffSum2 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with hProductAux7
  set K : ℝ := 10 + 5 * towerConst2 d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have hHNonneg : 0 ≤ H := Finset.sum_nonneg fun i _ => ht_nonneg _
  have hDiscNeZero := log_abs_discr_nonneg17 F
  have hSigma := normalized_log_norm_nonneg S
  have hQLower : 1 ≤ Q := by linarith
  have hLogTwo3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have hCoeffSumNonneg2 : 0 ≤ coeffSum2 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hFinrankTower : 0 ≤ towerConst2 d k := by
    simp only [towerConst2]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [hyperellipticConst_cast]
  change ht x ≤ (1 + coeffSum2) * K * Q
  have hFactorLower : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      height_root_le_poly_height_add_log_two (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + coeffSum2) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, hRankL, hFactorSpec4⟩ :=
    exists_three_root_field_discr_bound simple_extension_discriminant_bound hfm (by omega) hQLower (by linarith) hFactorLower
  rw [hd, hfNeZero] at hRankL hFactorSpec4
  set p := f.map (algebraMap F L) with hpDef
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hpPow : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := isIntegral_root_of_monic_integral hpPow hp hr₁
  have hi₂ := isIntegral_root_of_monic_integral hpPow hp hr₂
  have hi₃ := isIntegral_root_of_monic_integral hpPow hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have hSquarefreeP : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (hSquarefreeP _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (hSquarefreeP _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (hSquarefreeP _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have haevalEq : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (height_root_le_poly_height_add_log_two hfm (haevalEq he)).trans hFactorLower
  have hDerivative : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (haevalEq he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with hDeltaDef
  have hDeltaNonneg : δ ≠ 0 := by
    simp only [hDeltaDef, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨hDerivative hr₁, hDerivative hr₂⟩, hDerivative hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := primesAbove L S ∪ valuationSupport δ with hTDef
  have hLeOneDivT : ∀ v ∉ T, v.valuation L δ = 1 := fun v hWitness => by
    by_contra hNonzero
    exact hWitness (Finset.mem_union_right _ ((mem_valuationSupport_iff hDeltaNonneg).2 hNonzero))
  set X₀ := algebraMap F L x
  have hTLe2 : IsSIntegral T X₀ :=
    isSIntegral_mono (IsSIntegral.algebraMap2 hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [hpDef, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := cubic_power_valuations_outside hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ hTLe2 hLeOneDivT hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with hPEq
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [hPEq] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, hPowAux4⟩ := bounded_power_class_representative L T 2 P (by norm_num) hP0 hPow
  have hPLe : IsSIntegral T P := fun v hWitness => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (hTLe2 v hWitness) (valuation_le_one_of_is_integral8 v he))
    rw [hPEq, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have hTLeY : IsSIntegral T (a * β) := by
    refine IsSIntegral.of_pow2 (n := 2) two_pos fun v hWitness => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (valuation_le_one_of_is_integral8 v haI) (hPLe v hWitness)
  have hApply3 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ hTLe2
    hTLeY (by rw [← hPEq, hPa]; ring)
  rw [height_algebraMap_eq] at hApply3
  have hHtBound5 : ht a ≤ normalizedLogNormSum T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := hPowAux4
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hDerivHtLe : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := height_derivative_eval_le2 hfNeZero (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right hkReal hQLower
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) hQLower
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, hFactorLower]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [ht_sub_le a b, hte ha, hte hb, hLogTwo3, hQLower]
  have hDeltaHeight2 : ht δ ≤ K₁ * Q := by
    have m₁ := ht_mul_le (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := ht_mul_le (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := ht_mul_le (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := ht_mul_le ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have hMapMem := ht_mul_le (e₁ - e₂) (e₁ - e₃)
    have d₁ := hDerivHtLe hr₁
    have d₂ := hDerivHtLe hr₂
    have d₃ := hDerivHtLe hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have hK1Eq2 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, hMapMem, d₁, d₂, d₃, s₁, s₂, s₃, hK1Eq2]
  have hBoundAux4 : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht δ :=
    (normalized_log_norm_union_le _ _).trans
      (add_le_add (normalized_log_norm_primesAbove_le S) (support_log_norm_le_twice_ht δ))
  have hdAux5 := log_abs_discr_nonneg17 L
  have hT0 := normalized_log_norm_nonneg T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + normalizedLogNormSum T := by
    linarith [ht_nonneg a, ht_nonneg e₁, ht_nonneg e₂, ht_nonneg e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + normalizedLogNormSum T ≤
      K * Q := by
    have hProdLe4 : K * Q = 10 * Q + 5 * (towerConst2 d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, hHtBound5, hFactorSpec4, hBoundAux4, hDeltaHeight2, hQDef,
        hHNonneg, hDiscNeZero, hQLower, hProdLe4]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ coeffSum2 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        normalizedLogNormSum T) := hApply3
    _ ≤ coeffSum2 * (K * Q) := mul_le_mul hc' hB hB0 hCoeffSumNonneg2
    _ ≤ (1 + coeffSum2) * K * Q := by
      have : (1 + coeffSum2) * K * Q = coeffSum2 * (K * Q) + K * Q := by ring
      have hProdNonneg14 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end ReciprocalBoundConsequences
