/- Reading edition
Develops integrality, valuation, and height lemmas for number fields and bounds
discriminants of simple extensions. Adjoining three roots of a monic cubic-or-higher
polynomial gives explicit discriminant control and power valuations outside a finite set.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.Consequences.H.HeightInvarianceAndRootBound
public import P.Consequences.B.BoundedDegreeRootExtension

@[expose] public section

namespace ArithmeticResults.DiscriminantHeightBounds2

open NumberField IsDedekindDomain Module Polynomial StatementData

section Helpers

theorem log_abs_discr_nonneg17 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem valuation_le_one_of_is_integral8 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : IsIntegral ℤ z) : v.valuation L z ≤ 1 :=
  v.valuation_le_one (⟨z, hz⟩ : 𝓞 L)

theorem isIntegral_root_of_monic_integral {L : Type} [Field L] [NumberField L] {p : L[X]} (hm : p.Monic)
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e : L} (he : p.eval e = 0) : IsIntegral ℤ e := by
  have hl : p ∈ lifts (algebraMap (𝓞 L) L) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have : IsIntegral (𝓞 L) e := ⟨g, hgm, by rw [← eval_map, hg, he]⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) e this

theorem isIntegral_eval_of_integral_coeffs {L : Type} [Field L] {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {z : L} (hz : IsIntegral ℤ z) : IsIntegral ℤ (p.eval z) := by
  rw [eval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hp i).mul (hz.pow i)

theorem isSIntegral_mono {K : Type} [Field K] [NumberField K]
    {S T : Finset (HeightOneSpectrum (𝓞 K))} {x : K} (h : IsSIntegral S x) (hST : S ⊆ T) :
    IsSIntegral T x :=
  fun v hWitness => h v fun h' => hWitness (hST h')

theorem eq_one_of_mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  by_contra hNonzero
  have hlt : a < 1 := lt_of_le_of_ne ha hNonzero
  have : a * b < 1 := by
    calc a * b ≤ a * 1 := by gcongr
      _ = a := mul_one a
      _ < 1 := hlt
  exact absurd h this.ne

theorem valuation_eval_le_one {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {t : L}
    (ht : v.valuation L t ≤ 1) : v.valuation L (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' ht i)

end Helpers


section Taylor

variable {L : Type} [Field L] [NumberField L]

theorem valuation_eval_eq_of_simple_root (v : HeightOneSpectrum (𝓞 L)) {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x : L} (he : IsIntegral ℤ e) (hr : p.eval e = 0)
    (hd : v.valuation L (p.derivative.eval e) = 1)
    (hlt : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p with hq
  set R := divX (divX q)
  set t := x - e
  have hqLower : divX q = R * X + C (q.coeff 1) := by
    rw [← divX_mul_X_add (divX q), coeff_divX]
  have hqBound2 : q = (R * X + C (q.coeff 1)) * X + C (q.coeff 0) := by
    rw [← hqLower, divX_mul_X_add]
  have hEstimate20 : ∀ m : ℕ, IsIntegral ℤ (m : L) := fun m => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (m : ℤ))
  have hcoeff : ∀ n, IsIntegral ℤ (q.coeff n) := fun n => by
    rw [hq, taylor_coeff]
    refine isIntegral_eval_of_integral_coeffs (fun i => ?_) he
    rw [hasseDeriv_coeff]
    exact (hEstimate20 _).mul (hp _)
  have hR : ∀ n, v.valuation L (R.coeff n) ≤ 1 := fun n => by
    simp only [R, coeff_divX]
    exact valuation_le_one_of_is_integral8 v (hcoeff _)
  have hx : p.eval x = (R.eval t * t + p.derivative.eval e) * t := by
    have h1 : q.eval t = p.eval x := by rw [hq, taylor_eval, sub_add_cancel]
    have h2 : q.eval t = (R.eval t * t + q.coeff 1) * t + q.coeff 0 := by
      conv_lhs => rw [hqBound2]
      simp
    rw [← h1, h2, hq, taylor_coeff_zero, taylor_coeff_one, hr, add_zero]
  have hGSq2 : v.valuation L (R.eval t * t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    calc v.valuation L (R.eval t) * v.valuation L t ≤ 1 * v.valuation L t := by
          gcongr
          exact valuation_eval_le_one v hR hlt.le
      _ < 1 := by rw [one_mul]; exact hlt
  rw [hx, map_mul, Valuation.map_add_eq_of_lt_right _ hGSq2, hd, one_mul]

end Taylor

section Tower

theorem log_discr_simple_extension_le (hD : SimpleExtensionDiscriminantBound) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (ρ : L) (hgen : IntermediateField.adjoin K ({ρ} : Set L) = ⊤)
    {D k : ℕ} (hK : finrank ℚ K ≤ D) (hm : finrank K L ≤ k) {α Q : ℝ} (hQ : 1 ≤ Q)
    (hdisc : Real.log |(discr K : ℝ)| ≤ α * Q) (hρ : ht ρ ≤ Q) :
    Real.log |(discr L : ℝ)| ≤ (k * α + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)) * Q := by
  have h := hD K L ρ hgen
  have hK' : (finrank ℚ K : ℝ) ≤ D := by exact_mod_cast hK
  have hm' : (finrank K L : ℝ) ≤ k := by exact_mod_cast hm
  have h0 := log_abs_discr_nonneg17 K
  have hRhoPos : 0 ≤ ht ρ := ht_nonneg ρ
  have h1 : (finrank K L : ℝ) * Real.log |(discr K : ℝ)| ≤ k * (α * Q) :=
    mul_le_mul hm' hdisc h0 (Nat.cast_nonneg k)
  have h2 : 2 * (finrank ℚ K : ℝ) * (finrank K L : ℝ) ^ 2 *
      ((finrank ℚ K * finrank K L + 1) * ht ρ + 1) ≤
      2 * (D : ℝ) * (k : ℝ) ^ 2 * ((D * k + 1) * Q + Q) := by
    gcongr
  nlinarith

noncomputable def towerConst2 (D k : ℕ) : ℝ :=
  let α₁ : ℝ := k * 1 + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)
  let α₂ : ℝ := k * α₁ + 2 * (D * k : ℕ) * (k : ℝ) ^ 2 * ((D * k : ℕ) * k + 2)
  k * α₂ + 2 * (D * k * k : ℕ) * (k : ℝ) ^ 2 * ((D * k * k : ℕ) * k + 2)

end Tower

section Tower

theorem exists_three_root_field_discr_bound (hD : SimpleExtensionDiscriminantBound) {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hfm : f.Monic) (hk : 3 ≤ f.natDegree) {Q : ℝ} (hQ : 1 ≤ Q)
    (hDF : Real.log |(discr F : ℝ)| ≤ Q) (hH : coefficientHeightSum f + Real.log 2 ≤ Q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e₁ e₂ e₃ : L) (g : L[X]),
      f.map (algebraMap F L) = (X - C e₁) * ((X - C e₂) * ((X - C e₃) * g)) ∧
      finrank ℚ L ≤ finrank ℚ F * f.natDegree * f.natDegree * f.natDegree ∧
      Real.log |(discr L : ℝ)| ≤ towerConst2 (finrank ℚ F) f.natDegree * Q := by
  set k := f.natDegree with hkDef2
  set d := finrank ℚ F
  obtain ⟨L₁, _, _, _, e₁, he₁, hGenusB, hDegreeAux⟩ := exists_root_extension_degree_le (f := f) (by omega)
  set f₁ := f.map (algebraMap F L₁) with hProductDef
  have hr₁ : IsRoot f₁ e₁ := by
    rw [IsRoot, hProductDef, eval_map, ← aeval_def]; exact he₁
  set g₁ := f₁ /ₘ (X - C e₁)
  have hf₁ : f₁ = (X - C e₁) * g₁ := (mul_divByMonic_eq_iff_isRoot.2 hr₁).symm
  have hg₁ : g₁.natDegree = k - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₁), hProductDef, natDegree_map, natDegree_X_sub_C]
  obtain ⟨L₂, _, _, _, e₂, he₂, hGenE2, hTotalDegLe2⟩ := exists_root_extension_degree_le (f := g₁) (by omega)
  let _ : Algebra F L₂ := ((algebraMap L₁ L₂).comp (algebraMap F L₁)).toAlgebra
  set f₂ := g₁.map (algebraMap L₁ L₂) with hf2Def
  have hr₂ : IsRoot f₂ e₂ := by
    rw [IsRoot, hf2Def, eval_map, ← aeval_def]; exact he₂
  set g₂ := f₂ /ₘ (X - C e₂)
  have hf₂ : f₂ = (X - C e₂) * g₂ := (mul_divByMonic_eq_iff_isRoot.2 hr₂).symm
  have hg₂ : g₂.natDegree = k - 2 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₂), hf2Def, natDegree_map, natDegree_X_sub_C, hg₁]
    omega
  obtain ⟨L₃, _, _, _, e₃, heThreeEq, hGenE3, hDegreeThree3⟩ := exists_root_extension_degree_le (f := g₂) (by omega)
  let _ : Algebra F L₃ := ((algebraMap L₂ L₃).comp (algebraMap F L₂)).toAlgebra
  set f₃ := g₂.map (algebraMap L₂ L₃) with hf3Def
  have hr₃ : IsRoot f₃ e₃ := by
    rw [IsRoot, hf3Def, eval_map, ← aeval_def]; exact heThreeEq
  set g₃ := f₃ /ₘ (X - C e₃)
  have hf₃ : f₃ = (X - C e₃) * g₃ := (mul_divByMonic_eq_iff_isRoot.2 hr₃).symm
  have hF₂ : f.map (algebraMap F L₂) = (X - C (algebraMap L₁ L₂ e₁)) * ((X - C e₂) * g₂) := by
    have : f.map (algebraMap F L₂) = f₁.map (algebraMap L₁ L₂) := by
      rw [hProductDef, map_map]; rfl
    rw [this, hf₁, Polynomial.map_mul, ← hf2Def, hf₂]
    simp
  have hGraded2 : f.map (algebraMap F L₃) = (X - C (algebraMap L₂ L₃ (algebraMap L₁ L₂ e₁))) *
      ((X - C (algebraMap L₂ L₃ e₂)) * ((X - C e₃) * g₃)) := by
    have : f.map (algebraMap F L₃) = (f.map (algebraMap F L₂)).map (algebraMap L₂ L₃) := by
      rw [map_map]; rfl
    rw [this, hF₂, Polynomial.map_mul, Polynomial.map_mul, ← hf3Def, hf₃]
    simp
  have hRootE2 : aeval e₂ f = 0 := by
    rw [aeval_def, ← eval_map, hF₂]
    simp
  have hRootE3 : aeval e₃ f = 0 := by
    rw [aeval_def, ← eval_map, hGraded2]
    simp
  have hd₁ : finrank ℚ L₁ ≤ d * k := by
    rw [← Module.finrank_mul_finrank ℚ F L₁]
    exact Nat.mul_le_mul_left _ hDegreeAux
  have hd₂ : finrank ℚ L₂ ≤ d * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L₂]
    exact Nat.mul_le_mul hd₁ (hTotalDegLe2.trans (by omega))
  have hd₃ : finrank ℚ L₃ ≤ d * k * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₂ L₃]
    exact Nat.mul_le_mul hd₂ (hDegreeThree3.trans (by omega))
  have hΔ₁ := log_discr_simple_extension_le hD e₁ hGenusB (D := d) (k := k) le_rfl hDegreeAux hQ (α := 1)
    (by rw [one_mul]; exact hDF) ((height_root_le_poly_height_add_log_two hfm he₁).trans hH)
  have hDisc := log_discr_simple_extension_le hD e₂ hGenE2 (D := d * k) (k := k) hd₁ (hTotalDegLe2.trans (by omega)) hQ
    hΔ₁ ((height_root_le_poly_height_add_log_two hfm hRootE2).trans hH)
  have hThirdDelta := log_discr_simple_extension_le hD e₃ hGenE3 (D := d * k * k) (k := k) hd₂ (hDegreeThree3.trans (by omega)) hQ
    hDisc ((height_root_le_poly_height_add_log_two hfm hRootE3).trans hH)
  exact ⟨L₃, inferInstance, inferInstance, inferInstance, _, _, _, g₃, hGraded2, hd₃, hThirdDelta⟩

end Tower

section Power

variable {L : Type} [Field L] [NumberField L]

theorem cubic_power_valuations_outside {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {T : Finset (HeightOneSpectrum (𝓞 L))} {e₁ e₂ e₃ x y : L} (h₁ : IsIntegral ℤ e₁)
    (h₂ : IsIntegral ℤ e₂) (h₃ : IsIntegral ℤ e₃) (hr₁ : p.eval e₁ = 0) (hr₂ : p.eval e₂ = 0)
    (hr₃ : p.eval e₃ = 0) (hx : IsSIntegral T x)
    (hδ : ∀ v ∉ T, v.valuation L (p.derivative.eval e₁ * p.derivative.eval e₂ *
      p.derivative.eval e₃ * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))) = 1)
    (hy : y ^ 2 = p.eval x) (hy0 : p.eval x ≠ 0) :
    HasPowerValuationsOutside T 2 ((x - e₁) * (x - e₂) * (x - e₃)) := by
  intro v hWitness
  set V := v.valuation L
  have hI : ∀ {z : L}, IsIntegral ℤ z → V z ≤ 1 := fun hz => valuation_le_one_of_is_integral8 v hz
  have hd : ∀ {e : L}, IsIntegral ℤ e → IsIntegral ℤ (p.derivative.eval e) := fun he =>
    isIntegral_eval_of_integral_coeffs (fun i => by
      rw [coeff_derivative]
      exact (hp _).mul (by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := ((i : ℤ) + 1))))
      he
  have hValOne := hδ v hWitness
  have hA := hI ((h₁.sub h₂).mul (h₁.sub h₃) |>.mul (h₂.sub h₃))
  have hd₃ := hI (hd h₃)
  have hd₂ := hI (hd h₂)
  have hd₁ := hI (hd h₁)
  rw [map_mul, map_mul, map_mul] at hValOne
  have hValDerivProd : V (p.derivative.eval e₁) * V (p.derivative.eval e₂) * V (p.derivative.eval e₃) = 1 :=
    eq_one_of_mul_eq_one_of_le_one (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hA hValOne
  have hFixed8 : V ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) = 1 := by
    rw [mul_comm] at hValOne
    exact eq_one_of_mul_eq_one_of_le_one hA (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hValOne
  have u₁₂ := eq_one_of_mul_eq_one_of_le_one (mul_le_one' hd₁ hd₂) hd₃ hValDerivProd
  have u₃ : V (p.derivative.eval e₃) = 1 := by
    rw [mul_comm] at hValDerivProd; exact eq_one_of_mul_eq_one_of_le_one hd₃ (mul_le_one' hd₁ hd₂) hValDerivProd
  have u₁ := eq_one_of_mul_eq_one_of_le_one hd₁ hd₂ u₁₂
  have secondVolume : V (p.derivative.eval e₂) = 1 := by
    rw [mul_comm] at u₁₂; exact eq_one_of_mul_eq_one_of_le_one hd₂ hd₁ u₁₂
  rw [map_mul, map_mul] at hFixed8
  have h12 := hI (h₁.sub h₂)
  have h13 := hI (h₁.sub h₃)
  have h23 := hI (h₂.sub h₃)
  have hProdLe12 := eq_one_of_mul_eq_one_of_le_one (mul_le_one' h12 h13) h23 hFixed8
  have v₂₃ : V (e₂ - e₃) = 1 := by
    rw [mul_comm] at hFixed8; exact eq_one_of_mul_eq_one_of_le_one h23 (mul_le_one' h12 h13) hFixed8
  have v₁₂ := eq_one_of_mul_eq_one_of_le_one h12 h13 hProdLe12
  have v₁₃ : V (e₁ - e₃) = 1 := by
    rw [mul_comm] at hProdLe12; exact eq_one_of_mul_eq_one_of_le_one h13 h12 hProdLe12
  have hxv : V x ≤ 1 := hx v hWitness
  have hle : ∀ {e : L}, IsIntegral ℤ e → V (x - e) ≤ 1 := fun he =>
    (Valuation.map_sub _ _ _).trans (max_le hxv (hI he))
  have other : ∀ a b : L, V (a - b) = 1 → V (x - a) < 1 → V (x - b) = 1 := fun a b hab hxa => by
    rw [show x - b = (x - a) + (a - b) by ring, Valuation.map_add_eq_of_lt_right _ (hab ▸ hxa), hab]
  have hy2 : V (y ^ 2) = V (p.eval x) := by rw [hy]
  have hNonzero : ∀ {e : L}, p.eval e = 0 → V (x - e) ≠ 0 := fun he h0 => by
    rw [map_eq_zero, sub_eq_zero] at h0
    exact hy0 (h0 ▸ he)
  have hValNeZero : y ≠ 0 := by
    rintro rfl; exact hy0 (by rw [← hy]; ring)
  have close : ∀ {e : L}, p.eval e = 0 → V ((x - e₁) * (x - e₂) * (x - e₃)) = V (x - e) →
      V (p.eval x) = V (x - e) → ∃ w : L, w ≠ 0 ∧ V ((x - e₁) * (x - e₂) * (x - e₃) / w ^ 2) = 1 :=
    fun he hP hpx => ⟨y, hValNeZero, by rw [map_div₀, hy2, hP, hpx, div_self (hNonzero he)]⟩
  by_cases c₁ : V (x - e₁) < 1
  · refine close hr₁ ?_ (valuation_eval_eq_of_simple_root v hp h₁ hr₁ u₁ c₁)
    rw [map_mul, map_mul, other _ _ v₁₂ c₁, other _ _ v₁₃ c₁, mul_one, mul_one]
  by_cases c₂ : V (x - e₂) < 1
  · have v₂₁ : V (e₂ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₂
    refine close hr₂ ?_ (valuation_eval_eq_of_simple_root      v hp h₂ hr₂ secondVolume c₂)
    rw [map_mul, map_mul, other _ _ v₂₁ c₂, other _ _ v₂₃ c₂, one_mul, mul_one]
  by_cases c₃ : V (x - e₃) < 1
  · have v₃₁ : V (e₃ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₃
    have hValDiff : V (e₃ - e₂) = 1 := by rw [Valuation.map_sub_swap]; exact v₂₃
    refine close hr₃ ?_ (valuation_eval_eq_of_simple_root      v hp h₃ hr₃ u₃ c₃)
    rw [map_mul, map_mul, other _ _ v₃₁ c₃, other _ _ hValDiff c₃, one_mul, one_mul]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_pow, div_one, map_mul, map_mul, (hle h₁).antisymm (not_lt.1 c₁),
    (hle h₂).antisymm (not_lt.1 c₂), (hle h₃).antisymm (not_lt.1 c₃), one_mul, one_mul]

end Power

section EffectiveMixedShimuraModelForm

variable {L : Type} [Field L] [NumberField L]

theorem ht_sum_le_sum_add_log_two5 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

theorem ht_nat_cast_le_self (m : ℕ) : ht (m : L) ≤ m := by
  have h := ht_intCast2 (F := L) (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((m : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg m)]
  rcases le_total (m : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem height_eval_le_sum (p : L[X]) {n : ℕ} (hn : p.natDegree < n) (z : L) :
    ht (p.eval z) ≤ ∑ i ∈ Finset.range n, (ht (p.coeff i) + i * ht z + Real.log 2) := by
  rw [eval_eq_sum_range' hn]
  refine (ht_sum_le_sum_add_log_two5 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := ht_mul_le (p.coeff i) (z ^ i)
  rw [ht_pow] at this
  linarith

theorem height_derivative_eval_le2 {F : Type} [Field F] [NumberField F] [Algebra F L] {f : F[X]}
    {k : ℕ} (hk : f.natDegree = k) (hkBound5 : 1 ≤ k) {e : L} {B : ℝ} (he : ht e ≤ B) :
    ht ((f.map (algebraMap F L)).derivative.eval e) ≤ coefficientHeightSum f + k * (k + k * B + 1) := by
  have hdeg : (f.map (algebraMap F L)).derivative.natDegree < k := by
    rw [← hk, ← natDegree_map (algebraMap F L) (p := f)]
    exact natDegree_derivative_lt (by rw [natDegree_map]; omega)
  refine (height_eval_le_sum _ hdeg e).trans ?_
  have hLogTwo3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have he0 : 0 ≤ ht e := ht_nonneg e
  have hPointwise : ∀ i ∈ Finset.range k, ht ((f.map (algebraMap F L)).derivative.coeff i) + i * ht e +
      Real.log 2 ≤ ht (f.coeff (i + 1)) + (k + k * B + 1) := fun i hi => by
    have hik : (i : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hi; exact_mod_cast this
    rw [coeff_derivative, coeff_map, ← height_algebraMap_eq (L := L) (f.coeff (i + 1))]
    have h1 := ht_mul_le (algebraMap F L (f.coeff (i + 1))) ((i : L) + 1)
    have h2 := ht_nat_cast_le_self (L := L) (i + 1)
    push_cast at h2
    have h3 : (i : ℝ) * ht e ≤ k * B := by
      have : (i : ℝ) ≤ k := by linarith
      exact mul_le_mul this he he0 (Nat.cast_nonneg k)
    linarith
  refine (Finset.sum_le_sum hPointwise).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ i ∈ Finset.range k, ht (f.coeff (i + 1)) ≤ coefficientHeightSum f := by
    rw [coefficientHeightSum, hk, Finset.sum_range_succ']
    linarith [ht_nonneg (f.coeff 0)]
  linarith

end EffectiveMixedShimuraModelForm

end ArithmeticResults.DiscriminantHeightBounds2
