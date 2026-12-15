/- Reading edition
Uses valuations at simple roots and bounds on derivative heights to convert two-point
height estimates into computable bounds for S-integral solutions of squarefree polynomial
power equations.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements
public import P.Consequences.S.SuperellipticIntegralHeightBound
import P.Consequences.D.DiscriminantBoundViaGenerator

@[expose] public section

namespace ReciprocalBoundConsequences

open NumberField IsDedekindDomain Module StatementData ArithmeticResults Polynomial

def squarefreePowerHeightBound (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (d * k ^ 2 + 1), c j) * (30 * (d * k ^ 2) ^ 6) + 1

theorem squarefree_height_bound_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    squarefreePowerHeightBound c d k ≤ squarefreePowerHeightBound c' d k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun j _ => h j)) 1

private theorem sum_range_eq_nat_rec (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem squarefree_height_bound_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (squarefreePowerHeightBound c) := by
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hAddComp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hB : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 :=
    (hmul.comp Computable.fst (hmul.comp Computable.snd Computable.snd)).of_eq fun p => by ring
  have hS : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) (p.1 * p.2 ^ 2 + 1) :=
    Computable.nat_rec (hAddComp.comp hB (Computable.const 1)) (Computable.const 0)
      (hAddComp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hTwoLe : Computable fun p : ℕ × ℕ => p.1 * p.2 ^ 2 * (p.1 * p.2 ^ 2) :=
    hmul.comp hB hB
  have hSixthIterBound : Computable fun p : ℕ × ℕ => 30 * (p.1 * p.2 ^ 2) ^ 6 :=
    (hmul.comp (Computable.const 30) (hmul.comp (hmul.comp hTwoLe hTwoLe) hTwoLe)).of_eq fun p => by ring
  refine (hAddComp.comp (hmul.comp hS hSixthIterBound) (Computable.const 1)).of_eq fun p => ?_
  simp only [squarefreePowerHeightBound, sum_range_eq_nat_rec]
section Local

variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

private theorem valuation_le_one_of_integral {z : L} (hz : IsIntegral ℤ z) :
    v.valuation L z ≤ 1 :=
  v.valuation_le_one (K := L) (⟨z, hz⟩ : 𝓞 L)

private theorem valuation_nat_cast_le_one (n : ℕ) : v.valuation L (n : L) ≤ 1 := by
  simpa using v.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_eval_le_one {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1)
    {z : L} (hz : v.valuation L z ≤ 1) : v.valuation L (p.eval z) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' hz _)

private theorem valuation_eval_eq_sub_of_simple_root {p : L[X]}
    (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {e x : L} (he : v.valuation L e ≤ 1)
    (hpe : p.eval e = 0) (hd : v.valuation L (p.derivative.eval e) = 1)
    (hxe : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p
  set t := x - e
  have hq : ∀ i, v.valuation L (q.coeff i) ≤ 1 := fun i => by
    rw [taylor_coeff]
    refine valuation_eval_le_one v (fun n => ?_) he
    rw [hasseDeriv_coeff, map_mul]
    exact mul_le_one' (valuation_nat_cast_le_one v _) (hp _)
  have h0 : q.coeff 0 = 0 := by rw [taylor_coeff_zero, hpe]
  have h1 : (divX q).coeff 0 = p.derivative.eval e := by rw [coeff_divX, taylor_coeff_one]
  have hx : p.eval x = q.eval t := by rw [taylor_eval, sub_add_cancel]
  have e1 : q.eval t = t * (divX q).eval t := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp [h0]
  have e2 : (divX q).eval t = t * (divX (divX q)).eval t + p.derivative.eval e := by
    conv_lhs => rw [← X_mul_divX_add (divX q)]
    simp [h1]
  have hr : v.valuation L ((divX (divX q)).eval t) ≤ 1 :=
    valuation_eval_le_one v (fun i => by simpa [coeff_divX] using hq (i + 1 + 1)) hxe.le
  have hlt : v.valuation L (t * (divX (divX q)).eval t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) hxe
  rw [hx, e1, e2, map_mul, Valuation.map_add_eq_of_lt_right _ hlt, hd, mul_one]


private theorem local_power_sub_of_eval_eq_pow {T : Finset (HeightOneSpectrum (𝓞 L))} {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x y : L} (he : IsIntegral ℤ e) (hpe : p.eval e = 0)
    (hd : ∀ v ∉ T, v.valuation L (p.derivative.eval e) = 1) (hx : IsSIntegral T x) {m : ℕ}
    (hy : y ≠ 0) (hxy : y ^ m = p.eval x) : HasPowerValuationsOutside T m (x - e) := by
  intro v hWitness
  have hxe : x - e ≠ 0 := by
    rintro h
    rw [sub_eq_zero.mp h, hpe] at hxy
    exact hy (pow_eq_zero_iff'.mp hxy).1
  have hle : v.valuation L (x - e) ≤ 1 :=
    Valuation.map_sub_le _ (hx v hWitness) (valuation_le_one_of_integral v he)
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨y, hy, ?_⟩
    have key := valuation_eval_eq_sub_of_simple_root v
      (fun i => valuation_le_one_of_integral v (hp i)) (valuation_le_one_of_integral v he)
      hpe (hd v hWitness) hlt
    rw [← hxy] at key
    rw [map_div₀, key, div_self]
    exact (Valuation.ne_zero_iff _).mpr hxe
  · exact ⟨1, one_ne_zero, by simpa using heq⟩

end Local

section EffectiveMixedShimuraModelForm

private theorem height_sum_le {L : Type} [Field L] [NumberField L] {ι : Type} (s : Finset ι)
    (g : ι → L) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

private theorem height_nat_cast_le {L : Type} [Field L] [NumberField L] (n : ℕ) :
    ht (n : L) ≤ n := by
  have h := ht_intCast2 (F := L) (n : ℤ)
  push_cast at h
  rw [h]
  have : (0 : ℝ) < max (n : ℝ) 1 := lt_max_of_lt_right one_pos
  calc Real.log (max |(n : ℝ)| 1) = Real.log (max (n : ℝ) 1) := by rw [Nat.abs_cast]
    _ ≤ max (n : ℝ) 1 - 1 := Real.log_le_sub_one_of_pos this
    _ ≤ n := by
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem coeff_height_sum_nonneg (f : F[X]) : 0 ≤ coefficientHeightSum f :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

private theorem height_coeff_le_coeff_height_sum (f : F[X]) (i : ℕ) : ht (f.coeff i) ≤ coefficientHeightSum f := by
  rcases le_or_gt i f.natDegree with h | h
  · exact Finset.single_le_sum (f := fun j => ht (f.coeff j)) (fun j _ => ht_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [coeff_eq_zero_of_natDegree_lt h, ht_zero]
    exact coeff_height_sum_nonneg f

private theorem height_derivative_at_root_le {f : F[X]} (hf : f.Monic) {k : ℕ} (hk : f.natDegree = k)
    (hkBound5 : 1 ≤ k) {ρ : L} (hρ : aeval ρ f = 0) :
    ht (aeval ρ (derivative f)) ≤ 3 * k ^ 2 * (1 + coefficientHeightSum f) := by
  set H := coefficientHeightSum f
  have hH := coeff_height_sum_nonneg f
  have hRhoHeight : ht ρ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hf hρ, Real.log_two_lt_d9]
  have hlt : (derivative f).natDegree < k := hk ▸ natDegree_derivative_lt (by omega)
  rw [aeval_eq_sum_range' hlt]
  refine (height_sum_le _ _).trans ?_
  have hPointwise : ∀ i ∈ Finset.range k,
      ht ((derivative f).coeff i • ρ ^ i) + Real.log 2 ≤ H + k + k * (H + 1) + 1 := by
    intro i hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    rw [Algebra.smul_def, coeff_derivative]
    have h1 := ht_mul_le (algebraMap F L (f.coeff (i + 1) * (i + 1))) (ρ ^ i)
    rw [height_algebraMap_eq, ht_pow] at h1
    have h2 := ht_mul_le (f.coeff (i + 1)) ((i : F) + 1)
    have h3 : ht ((i : F) + 1) ≤ k := by
      have := height_nat_cast_le (L := F) (i + 1)
      push_cast at this
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hi
      push_cast at this
      linarith
    have h4 := height_coeff_le_coeff_height_sum f (i + 1)
    have h5 : (i : ℝ) * ht ρ ≤ k * (H + 1) :=
      mul_le_mul hi' hRhoHeight (ht_nonneg ρ) (by positivity)
    linarith [Real.log_two_lt_d9]
  refine (Finset.sum_le_sum hPointwise).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hkBound5
  have hKLe : (k : ℝ) ≤ k ^ 2 := by nlinarith
  have hkAux : (k : ℝ) * H ≤ k ^ 2 * H := mul_le_mul_of_nonneg_right hKLe hH
  nlinarith

end EffectiveMixedShimuraModelForm

section Preliminaries9

variable {F : Type} [Field F] [NumberField F]

private theorem log_abs_discr_nonneg8 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast this

omit [NumberField F] in
private theorem integral_root_of_monic_integral {L : Type} [Field L] [NumberField L] [Algebra F L]
    {f : F[X]} (hMon : f.Monic) (hdeg : f.natDegree ≠ 0) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    {ρ : L} (hρ : aeval ρ f = 0) : IsIntegral ℤ ρ :=
  IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := f.map (algebraMap F L)) (hMon.map _)
    (by rwa [natDegree_map]) (by rw [eval_map_algebraMap, hρ]; exact isIntegral_zero)
    (fun i => by rw [coeff_map]; exact (hint i).algebraMap)

private theorem log_discriminant_bound_of_degree_le {lL lK2 h H₁ : ℝ} {n hDerivXi B : ℕ} (hn : n ≤ B) (hd : hDerivXi ≤ B)
    (hB : 1 ≤ B) (hLMem2 : 0 ≤ lK2) (hhNonneg2 : 0 ≤ h) (hh : h ≤ H₁) (hH₁ : 1 ≤ H₁)
    (hStep17 : lL ≤ n * lK2 + 2 * hDerivXi * (n : ℝ) ^ 2 * ((hDerivXi * n + 1) * h + 1)) :
    lL ≤ B * lK2 + 6 * (B : ℝ) ^ 5 * H₁ := by
  have hn' : (n : ℝ) ≤ B := by exact_mod_cast hn
  have hd' : (hDerivXi : ℝ) ≤ B := by exact_mod_cast hd
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (n : ℝ) * lK2 ≤ B * lK2 := mul_le_mul_of_nonneg_right hn' hLMem2
  have h2 : 2 * hDerivXi * (n : ℝ) ^ 2 * ((hDerivXi * n + 1) * h + 1) ≤
      2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) := by
    gcongr
  have h3 : (B * B + 1 : ℝ) * H₁ + 1 ≤ 3 * (B : ℝ) ^ 2 * H₁ := by
    have hBLe2 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hB'
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ H₁) hBLe2
    nlinarith
  have h4 : 2 * B * (B : ℝ) ^ 2 * ((B * B + 1) * H₁ + 1) ≤ 2 * B * (B : ℝ) ^ 2 * (3 * B ^ 2 * H₁) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

private theorem exists_degree_squarefree_height_bound (hDiscr3 : SimpleExtensionDiscriminantBound) {c : ℕ → ℝ}
    (hc : ∀ D, TwoPowerDifferencesBoundAt D (c D)) {k : ℕ} (hk : 2 ≤ k) {f : F[X]} (hMon : f.Monic)
    (hdeg : f.natDegree = k) (hsq : Squarefree f) (hint : ∀ i, IsIntegral ℤ (f.coeff i))
    (S : Finset (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 3 ≤ m) {x y : F}
    (hx : IsSIntegral S x) (hy : y ≠ 0) (hxy : y ^ m = f.eval x) :
    ∃ D ≤ finrank ℚ F * k ^ 2, ht x ≤ |c D| * (30 * ((finrank ℚ F * k ^ 2 : ℕ) : ℝ) ^ 6 *
      (1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| + normalizedLogNormSum S)) := by
  classical
  set d := finrank ℚ F with hd
  set H := coefficientHeightSum f with hHDef
  set onePlusLogAbsDiscriminant := Real.log |(discr F : ℝ)| with hLD
  set B := d * k ^ 2 with hBDef
  have hH : 0 ≤ H := coeff_height_sum_nonneg f
  have hLogDiscrNonneg2 : 0 ≤ onePlusLogAbsDiscriminant := log_abs_discr_nonneg8 F
  have hBasicBound : 1 ≤ d := Module.finrank_pos
  have hKLe : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hkReal : f.natDegree ≠ 0 := by omega
  obtain ⟨L₁, _, _, _, e₁, he₁, hAdjOne, hn₁⟩ := exists_root_extension_degree_le (f := f) (by omega)
  have heOneRoot : IsRoot (f.map (algebraMap F L₁)) e₁ := by
    simpa [IsRoot] using he₁
  set g := f.map (algebraMap F L₁) /ₘ (X - C e₁) with hg
  have hfg : (X - C e₁) * g = f.map (algebraMap F L₁) := mul_divByMonic_eq_iff_isRoot.mpr heOneRoot
  have hgDegree : g.natDegree = k - 1 := by
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C e₁), natDegree_map, hdeg, natDegree_X_sub_C]
  have hControl4 : g.eval e₁ ≠ 0 := by
    have h := hsep.aeval_derivative_ne_zero he₁
    rw [← eval_map_algebraMap, ← derivative_map, ← hfg] at h
    simpa [derivative_mul] using h
  obtain ⟨L, _, _, _, e₂, he₂, hExtensionSpec10, hn₂⟩ := exists_root_extension_degree_le (f := g) (by omega)
  let _ : Algebra F L := ((algebraMap L₁ L).comp (algebraMap F L₁)).toAlgebra
  have : IsScalarTower F L₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set E₁ := algebraMap L₁ L e₁ with hEOneDef2
  have hWithin : aeval E₁ f = 0 := by rw [aeval_algebraMap_apply, he₁, map_zero]
  have hESecond : aeval e₂ f = 0 := by
    rw [← aeval_map_algebraMap L₁, ← hfg, map_mul, he₂, mul_zero]
  have hNonzero : E₁ ≠ e₂ := by
    intro h
    apply hControl4
    have h' : aeval E₁ g = 0 := h ▸ he₂
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at h'
    exact (map_eq_zero _).mp h'
  have hEOneIntegral : IsIntegral ℤ E₁ := integral_root_of_monic_integral hMon hkReal hint hWithin
  have heTwoIntegral : IsIntegral ℤ e₂ := integral_root_of_monic_integral hMon hkReal hint hESecond
  have hFinrankTower4 : finrank ℚ L₁ = d * finrank F L₁ := (Module.finrank_mul_finrank ℚ F L₁).symm
  have hDegreeBound : finrank ℚ L = finrank ℚ L₁ * finrank L₁ L :=
    (Module.finrank_mul_finrank ℚ L₁ L).symm
  have hFinrankFirst : finrank F L₁ ≤ k := hdeg ▸ hn₁
  have hFinrankSecond : finrank L₁ L ≤ k := by omega
  have hFinrankFirstBound : finrank ℚ L₁ ≤ B := by
    rw [hFinrankTower4, hBDef]; exact Nat.mul_le_mul_left d (hFinrankFirst.trans hKLe)
  have hHeightSum : finrank ℚ L ≤ B := by
    rw [hDegreeBound, hFinrankTower4, hBDef, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left d hFinrankFirst) hFinrankSecond
  have hH₁ : 1 ≤ H + 1 := by linarith
  have heOneHeight : ht e₁ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMon he₁, Real.log_two_lt_d9]
  have hEOneHeight : ht E₁ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMon hWithin, Real.log_two_lt_d9]
  have heTwoHeight : ht e₂ ≤ H + 1 := by
    linarith [height_root_le_poly_height_add_log_two hMon hESecond, Real.log_two_lt_d9]
  have hLogDiscrBound2 : Real.log |(discr L₁ : ℝ)| ≤ B * onePlusLogAbsDiscriminant + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    log_discriminant_bound_of_degree_le (hFinrankFirst.trans (hKLe.trans (Nat.le_mul_of_pos_left _ hBasicBound)))
      (Nat.le_mul_of_pos_right d (by positivity)) hB1 hLogDiscrNonneg2 (ht_nonneg _) heOneHeight hH₁
      (hDiscr3 F L₁ e₁ hAdjOne)
  have hDL : Real.log |(discr L : ℝ)| ≤
      B * Real.log |(discr L₁ : ℝ)| + 6 * (B : ℝ) ^ 5 * (H + 1) :=
    log_discriminant_bound_of_degree_le (hFinrankSecond.trans (hKLe.trans (Nat.le_mul_of_pos_left _ hBasicBound))) hFinrankFirstBound hB1
      (log_abs_discr_nonneg8 L₁) (ht_nonneg _) heTwoHeight hH₁ (hDiscr3 L₁ L e₂ hExtensionSpec10)
  set d₁ := aeval E₁ (derivative f)
  set d₂ := aeval e₂ (derivative f)
  have hd₁ : d₁ ≠ 0 := hsep.aeval_derivative_ne_zero hWithin
  have hd₂ : d₂ ≠ 0 := hsep.aeval_derivative_ne_zero hESecond
  set T := primesAbove L S ∪ (valuationSupport d₁ ∪ valuationSupport d₂) with hT
  have hT3 : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht d₁ + 2 * ht d₂ := by
    have := (normalized_log_norm_union_le (primesAbove L S) (valuationSupport d₁ ∪ valuationSupport d₂)).trans
      (add_le_add (normalized_log_norm_primesAbove_le S) ((normalized_log_norm_union_le _ _).trans
        (add_le_add (support_log_norm_le_twice_ht d₁) (support_log_norm_le_twice_ht d₂))))
    linarith
  have hDerivHeightFirst := height_derivative_at_root_le hMon hdeg (by omega) hWithin
  have hDerivHeightSecond := height_derivative_at_root_le hMon hdeg (by omega) hESecond
  set p := f.map (algebraMap F L)
  have hpAux9 : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have hxL : IsSIntegral T (algebraMap F L x) := fun v hWitness =>
    IsSIntegral.algebraMap2 hx v fun h => hWitness (Finset.mem_union_left _ h)
  have hyL : algebraMap F L y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have hMapPowEval : algebraMap F L y ^ m = p.eval (algebraMap F L x) := by
    rw [← map_pow, hxy, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have hunit : ∀ {z : L} (hz : z ≠ 0), ∀ v ∉ valuationSupport z, v.valuation L z = 1 :=
    fun hz v hWitness => not_not.mp fun h => hWitness ((mem_valuationSupport_iff hz).mpr h)
  have hPowerValOne : HasPowerValuationsOutside T m (algebraMap F L x - E₁) :=
    local_power_sub_of_eval_eq_pow hpAux9 hEOneIntegral (by rw [eval_map_algebraMap, hWithin])
      (fun v hWitness => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₁ v fun h => hWitness (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      hxL hyL hMapPowEval
  have hPowerValTwo : HasPowerValuationsOutside T m (algebraMap F L x - e₂) :=
    local_power_sub_of_eval_eq_pow hpAux9 heTwoIntegral (by rw [eval_map_algebraMap, hESecond])
      (fun v hWitness => by
        rw [derivative_map, eval_map_algebraMap]
        exact hunit hd₂ v fun h => hWitness (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      hxL hyL hMapPowEval
  have hNonzero5 : ∀ {e : L}, aeval e f = 0 → algebraMap F L x ≠ e := by
    intro e he h
    rw [h, eval_map_algebraMap, he] at hMapPowEval
    exact hyL (pow_eq_zero_iff'.mp hMapPowEval).1
  have htwo := hc (finrank ℚ L) L rfl T m E₁ e₂ (algebraMap F L x) hm hEOneIntegral heTwoIntegral hNonzero hxL
    (hNonzero5 hWithin) (hNonzero5 hESecond) hPowerValOne hPowerValTwo
  rw [height_algebraMap_eq] at htwo
  refine ⟨finrank ℚ L, hHeightSum, ?_⟩
  set Q := 1 + ht E₁ + ht e₂ + Real.log |(discr L : ℝ)| + normalizedLogNormSum T
  have hQNonneg : 0 ≤ Q := by
    have := normalized_log_norm_nonneg T
    have := log_abs_discr_nonneg8 L
    have := ht_nonneg E₁
    have := ht_nonneg e₂
    positivity
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hkBound6 : ((k : ℝ)) ^ 2 ≤ B := by
    have : k ^ 2 ≤ B := Nat.le_mul_of_pos_left _ hBasicBound
    exact_mod_cast this
  have hTwoLe : (B : ℝ) ≤ B ^ 6 := le_self_pow₀ hB' (by norm_num)
  have hBSqLeSixth : (B : ℝ) ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hBBound7 : (B : ℝ) ^ 5 ≤ B ^ 6 := pow_le_pow_right₀ hB' (by norm_num)
  have hN := normalized_log_norm_nonneg S
  have hQ : Q ≤ 30 * (B : ℝ) ^ 6 * (1 + H + onePlusLogAbsDiscriminant + normalizedLogNormSum S) := by
    have h1 : (B : ℝ) * Real.log |(discr L₁ : ℝ)| ≤ B * (B * onePlusLogAbsDiscriminant + 6 * (B : ℝ) ^ 5 * (H + 1)) :=
      mul_le_mul_of_nonneg_left hLogDiscrBound2 (by positivity)
    have h2 : (B : ℝ) ^ 2 * onePlusLogAbsDiscriminant ≤ B ^ 6 * onePlusLogAbsDiscriminant := mul_le_mul_of_nonneg_right hBSqLeSixth hLogDiscrNonneg2
    have h3 : (B : ℝ) ^ 5 * (H + 1) ≤ B ^ 6 * (H + 1) := mul_le_mul_of_nonneg_right hBBound7 (by linarith)
    have h4 : (k : ℝ) ^ 2 * (1 + H) ≤ B ^ 6 * (1 + H) :=
      mul_le_mul_of_nonneg_right (hkBound6.trans hTwoLe) (by linarith)
    have h5 : normalizedLogNormSum S ≤ B ^ 6 * normalizedLogNormSum S := le_mul_of_one_le_left hN (hB'.trans hTwoLe)
    have h6 : (1 : ℝ) ≤ B ^ 6 := hB'.trans hTwoLe
    nlinarith
  calc ht x ≤ c (finrank ℚ L) * Q := htwo
    _ ≤ |c (finrank ℚ L)| * Q := mul_le_mul_of_nonneg_right (le_abs_self _) hQNonneg
    _ ≤ _ := by
      rw [show ((d * k ^ 2 : ℕ) : ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _)

end Preliminaries9

theorem fifth_bound_of_second_bound {c : ℕ → ℕ} (hc : twoRootSuperellipticFamily c) :
    superellipticFamily (squarefreePowerHeightBound c) := by
  intro d k hk F _ _ hF f hMon hdeg hsq hint S m x y hm hx _ hxy
  subst hF
  have hc' : ∀ D, TwoPowerDifferencesBoundAt D ((c D : ℕ) : ℝ) := hc
  set B := finrank ℚ F * k ^ 2 with hBDef
  set sc := ∑ j ∈ Finset.range (B + 1), ((c j : ℕ) : ℝ) with hFourK
  have hconst : ((squarefreePowerHeightBound c (finrank ℚ F) k : ℕ) : ℝ) =
      sc * (30 * ((B : ℕ) : ℝ) ^ 6) + 1 := by
    simp only [squarefreePowerHeightBound, hFourK, hBDef]
    push_cast
    ring
  rw [hconst]
  set R := 1 + coefficientHeightSum f + Real.log |(discr F : ℝ)| + normalizedLogNormSum S
  have hR : 1 ≤ R := by
    have := coeff_height_sum_nonneg f
    have := log_abs_discr_nonneg8 F
    have := normalized_log_norm_nonneg S
    linarith
  have hC : 0 ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rcases eq_or_ne y 0 with rfl | hy
  · have hRoot5 : aeval x f = 0 := by
      have hCubeLe : 3 ≤ m := hm
      rw [coe_aeval_eq_eval, ← hxy, zero_pow (by omega)]
    have h := height_root_le_poly_height_add_log_two (L := F) hMon hRoot5
    have : ht x ≤ R := by linarith [Real.log_two_lt_d9, log_abs_discr_nonneg8 F, normalized_log_norm_nonneg S]
    nlinarith
  · obtain ⟨D, hD, hb⟩ := exists_degree_squarefree_height_bound simple_extension_discriminant_bound (c := fun j => ((c j : ℕ) : ℝ)) hc' hk hMon
      hdeg hsq hint S hm hx hy hxy
    rw [Nat.abs_cast] at hb
    have hDAux3 : ((c D : ℕ) : ℝ) ≤ sc :=
      Finset.single_le_sum (f := fun j => ((c j : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have hThirtyLe : 0 ≤ 30 * ((B : ℕ) : ℝ) ^ 6 * R := by
      have : (0 : ℝ) ≤ R := by linarith
      positivity
    calc ht x ≤ ((c D : ℕ) : ℝ) * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := hb
      _ ≤ sc * (30 * ((B : ℕ) : ℝ) ^ 6 * R) := mul_le_mul_of_nonneg_right hDAux3 hThirtyLe
      _ ≤ _ := by nlinarith

end ReciprocalBoundConsequences
