/- Reading edition
Constructs polynomial relations between each coordinate and a polynomial value to bound
heights of integer points on a curve outside finitely many exceptional values.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace CurveHeightBounds
open MvPolynomial

theorem exists_common_denominator_val (f : BinaryPolynomial2) : ∃ D : ℕ, 0 < D ∧ ∀ z : ℤ × ℤ, ∃ s : ℤ, val f z = s / D := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact ⟨a.den, a.den_pos, fun z => ⟨a.num, by simp [val, ev, Rat.num_div_den]⟩⟩
  | add p q hp hq =>
    obtain ⟨D₁, hDBound, h₁⟩ := hp
    obtain ⟨D₂, hNondeg3, h₂⟩ := hq
    refine ⟨D₁ * D₂, Nat.mul_pos hDBound hNondeg3, fun z => ?_⟩
    obtain ⟨s₁, e₁⟩ := h₁ z
    obtain ⟨s₂, e₂⟩ := h₂ z
    refine ⟨s₁ * D₂ + s₂ * D₁, ?_⟩
    have hWitness : val (p + q) z = val p z + val q z := by simp [val, ev]
    rw [hWitness, e₁, e₂]
    have : (D₁ : ℚ) ≠ 0 := by positivity
    have : (D₂ : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  | mul_X p i hp =>
    obtain ⟨D, hD, h⟩ := hp
    refine ⟨D, hD, fun z => ?_⟩
    obtain ⟨s, e⟩ := h z
    have hWitness : val (p * X i) z = val p z * ![(z.1 : ℚ), (z.2 : ℚ)] i := by simp [val, ev]
    fin_cases i
    · exact ⟨s * z.1, by rw [hWitness, e]; push_cast; ring⟩
    · exact ⟨s * z.2, by rw [hWitness, e]; push_cast; ring⟩

theorem abs_eval_bounded_below_at_infinity (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∃ R₀ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, R₀ ≤ |x| → ε ≤ |p.eval₂ (Rat.castHom ℝ) x| := by
  by_cases hd : 0 < p.degree
  · have ht := Polynomial.tendsto_abv_eval₂_atTop (Rat.castHom ℝ) (abs : ℝ → ℝ) p hd
      (by simpa using hp) (l := Filter.comap abs Filter.atTop) (z := id) Filter.tendsto_comap
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1
      (Filter.eventually_comap.1 (ht.eventually_ge_atTop 1))
    exact ⟨R₀, 1, one_pos, fun x hx => hR₀ |x| hx x rfl⟩
  · rw [not_lt] at hd
    rw [Polynomial.eq_C_of_degree_le_zero hd] at hp ⊢
    refine ⟨0, |((p.coeff 0 : ℚ) : ℝ)|, ?_, fun x _ => by simp⟩
    have : p.coeff 0 ≠ 0 := fun h => hp (by simp [h])
    positivity

theorem root_abs_le_coeff_sum_ratio {N : ℕ} (b : Fin N → ℝ) (d : Fin N) (x : ℝ) (hd : b d ≠ 0)
    (hz : ∀ i, d < i → b i = 0) (h : ∑ i, b i * x ^ (i : ℕ) = 0) :
    |x| ≤ 1 + (∑ i, |b i|) / |b d| := by
  have hS : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hBounded3 : 0 < |b d| := abs_pos.2 hd
  rcases le_or_gt |x| 1 with hx | hx
  · have : 0 ≤ (∑ i, |b i|) / |b d| := div_nonneg hS hBounded3.le
    linarith
  have hx0 : 0 < |x| := by linarith
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => b i * x ^ (i : ℕ)) (Finset.mem_univ d)
  rw [h] at hsplit
  have h1 : |b d| * |x| ^ (d : ℕ) ≤
      ∑ i ∈ Finset.univ.erase d, |b i| * (|x| ^ (d : ℕ) / |x|) := by
    have e : b d * x ^ (d : ℕ) = -∑ i ∈ Finset.univ.erase d, b i * x ^ (i : ℕ) := by
      linarith
    calc |b d| * |x| ^ (d : ℕ) = |∑ i ∈ Finset.univ.erase d, b i * x ^ (i : ℕ)| := by
          rw [← abs_pow, ← abs_mul, e, abs_neg]
      _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
    · gcongr
      rw [le_div_iff₀ hx0, ← pow_succ]
      exact pow_le_pow_right₀ hx.le hlt
    · simp [hz i hgt]
  have h2 : ∑ i ∈ Finset.univ.erase d, |b i| * (|x| ^ (d : ℕ) / |x|) ≤
      (∑ i, |b i|) * (|x| ^ (d : ℕ) / |x|) := by
    rw [← Finset.sum_mul]
    gcongr
    exact Finset.erase_subset _ _
  have h3 := h1.trans h2
  rw [mul_div_assoc', le_div_iff₀ hx0] at h3
  have hxd : 0 < |x| ^ (d : ℕ) := pow_pos hx0 _
  have h4 : |b d| * |x| ≤ ∑ i, |b i| := by
    refine le_of_mul_le_mul_right ?_ hxd
    linarith [h3]
  have : |x| ≤ (∑ i, |b i|) / |b d| := by
    rw [le_div_iff₀ hBounded3]
    linarith
  linarith


def monoExp3 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem binary_exponent_zero3 (a b : ℕ) : monoExp3 a b 0 = a := by simp [monoExp3]

@[simp] theorem binary_exponent_one2 (a b : ℕ) : monoExp3 a b 1 = b := by simp [monoExp3]

theorem eq_binary_exponent2 (s : Fin 2 →₀ ℕ) : s = monoExp3 (s 0) (s 1) := by
  ext i
  fin_cases i <;> simp

theorem eq_zero_of_box_coeff_eq_zero {p : BinaryPolynomial2} {m : ℕ} (hdeg : ∀ i, p.degreeOf i ≤ m)
    (hc : ∀ a b : Fin (m + 1), p.coeff (monoExp3 a b) = 0) : p = 0 := by
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hs
  have h0 := le_degreeOf_of_mem_support 0 (mem_support_iff.2 hs)
  have h1 := le_degreeOf_of_mem_support 1 (mem_support_iff.2 hs)
  apply hs
  rw [eq_binary_exponent2 s]
  exact hc ⟨s 0, by linarith [hdeg 0]⟩ ⟨s 1, by linarith [hdeg 1]⟩

theorem degree_of_linear_combination_le {ι : Type*} [Fintype ι] (i : Fin 2) (c : ι → ℚ) (v : ι → BinaryPolynomial2)
    (B : ℕ) (hWitness : ∀ j, (v j).degreeOf i ≤ B) : (∑ j, c j • v j).degreeOf i ≤ B := by
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j _ => ?_)
  rw [smul_eq_C_mul]
  exact (degreeOf_C_mul_le _ _ _).trans (hWitness j)

theorem coeff_sum_smul_monomial2 {l : ℕ} (h : Fin (l + 1) × Fin (l + 1) → ℚ)
    (exists_fourth_roots : Fin (l + 1) × Fin (l + 1)) :
    (∑ ad_mul_zero, h ad_mul_zero • (monomial (monoExp3 ad_mul_zero.1 ad_mul_zero.2) 1 :
        BinaryPolynomial2)).coeff (monoExp3 exists_fourth_roots.1 exists_fourth_roots.2) =
      h exists_fourth_roots := by
  rw [coeff_sum, Finset.sum_eq_single exists_fourth_roots]
  · simp
  · intro ad_mul_zero _ hNonzero
    rw [coeff_smul, coeff_monomial]
    split_ifs with heq
    · refine absurd (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) hNonzero
      · simpa using congrArg (· 0) heq
      · simpa using congrArg (· 1) heq
    · exact smul_zero _
  · simp

theorem exists_coordinate_relation_mod_curve (f G : BinaryPolynomial2) (hG : G ≠ 0) (k : Fin 2) :
    ∃ (n : ℕ) (c : Fin (n + 1) × Fin (n + 1) → ℚ), c ≠ 0 ∧
      G ∣ ∑ ij, c ij • (X k ^ (ij.1 : ℕ) * f ^ (ij.2 : ℕ)) := by
  obtain ⟨e, he⟩ : ∃ e, e = G.degreeOf 0 + G.degreeOf 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = f.degreeOf 0 + f.degreeOf 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * e * (d + 1) + 2 * e + 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = n * (d + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = l + e := ⟨_, rfl⟩
  let L₁ := Fintype.linearCombination ℚ (fun ij : Fin (n + 1) × Fin (n + 1) =>
    (X k ^ (ij.1 : ℕ) * f ^ (ij.2 : ℕ) : BinaryPolynomial2))
  let L₂ := Fintype.linearCombination ℚ (fun exists_fourth_roots : Fin (l + 1) × Fin (l + 1) =>
    (monomial (monoExp3 exists_fourth_roots.1 exists_fourth_roots.2) 1 : BinaryPolynomial2))
  let intCast_mulVec_eq : BinaryPolynomial2 →ₗ[ℚ] (Fin (m + 1) × Fin (m + 1) → ℚ) :=
    LinearMap.pi fun exists_fourth_roots => lcoeff ℚ (monoExp3 exists_fourth_roots.1 exists_fourth_roots.2)
  let Ψ := intCast_mulVec_eq ∘ₗ (L₁ ∘ₗ LinearMap.fst ℚ _ _ - LinearMap.mulLeft ℚ G ∘ₗ L₂ ∘ₗ LinearMap.snd ℚ _ _)
  have hrank : Module.finrank ℚ (Fin (m + 1) × Fin (m + 1) → ℚ) <
      Module.finrank ℚ ((Fin (n + 1) × Fin (n + 1) → ℚ) × (Fin (l + 1) × Fin (l + 1) → ℚ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin]
    subst hm hl hn
    nlinarith [Nat.zero_le (e * d), Nat.zero_le (e * e), Nat.zero_le (e * d * e)]
  obtain ⟨⟨c, h⟩, hmem, hNonzero⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Ψ) hrank)
  have hΨ : Ψ (c, h) = intCast_mulVec_eq (L₁ c - G * L₂ h) := rfl
  rw [LinearMap.mem_ker, hΨ] at hmem
  have hDf2 : ∀ i : Fin 2, f.degreeOf i ≤ d := by
    intro i
    fin_cases i <;> simp [hd]
  have hDLeG : ∀ i : Fin 2, G.degreeOf i ≤ e := by
    intro i
    fin_cases i <;> simp [he]
  have hXsAux : ∀ i : Fin 2, (X k : BinaryPolynomial2).degreeOf i ≤ 1 := by
    intro i
    classical
    rw [degreeOf_X]
    split_ifs <;> simp
  have hP : L₁ c - G * L₂ h = 0 := by
    refine eq_zero_of_box_coeff_eq_zero (m := m) (fun i => ?_) (fun a b => congrFun hmem (a, b))
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
    · refine degree_of_linear_combination_le i c _ m fun ij => ?_
      refine (degreeOf_mul_le i _ _).trans ?_
      have h1 := (degreeOf_pow_le i (X k : BinaryPolynomial2) ij.1).trans (Nat.mul_le_mul_left _ (hXsAux i))
      have h2 := (degreeOf_pow_le i f ij.2).trans (Nat.mul_le_mul_left _ (hDf2 i))
      have h3 : (ij.2 : ℕ) * d ≤ n * d := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 ij.2.isLt)
      have h4 := Nat.lt_succ_iff.1 ij.1.isLt
      subst hm hl
      nlinarith
    · refine (degreeOf_mul_le i _ _).trans ?_
      have h1 : (L₂ h).degreeOf i ≤ l := by
        refine degree_of_linear_combination_le i h _ l fun exists_fourth_roots => ?_
        rw [degreeOf_monomial_eq _ _ one_ne_zero]
        fin_cases i
        · simpa using Nat.lt_succ_iff.1 exists_fourth_roots.1.isLt
        · simpa using Nat.lt_succ_iff.1 exists_fourth_roots.2.isLt
      have h2 := hDLeG i
      omega
  rw [sub_eq_zero] at hP
  refine ⟨n, c, fun hc => hNonzero ?_, L₂ h, hP⟩
  have hL₂ : L₂ h = 0 := by
    rw [hc, map_zero, eq_comm, mul_eq_zero] at hP
    exact hP.resolve_left hG
  have hh : h = 0 := by
    funext exists_fourth_roots
    have := congrArg (fun p : BinaryPolynomial2 => p.coeff (monoExp3 exists_fourth_roots.1 exists_fourth_roots.2)) hL₂
    simp only [L₂, Fintype.linearCombination_apply, coeff_sum_smul_monomial2] at this
    simpa using this
  rw [hc, hh]
  rfl

def rowPolynomial {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → ℚ) (i : Fin (n + 1)) : Polynomial ℚ :=
  ∑ j : Fin (n + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ (j : ℕ)

theorem coeff_auxiliary_polynomial {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → ℚ) (i j : Fin (n + 1)) :
    (rowPolynomial c i).coeff j = c (i, j) := by
  simp [rowPolynomial, Fin.val_inj]

theorem eval_auxiliary_polynomial {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → ℚ) (i : Fin (n + 1)) (r : ℝ) :
    (rowPolynomial c i).eval₂ (Rat.castHom ℝ) r = ∑ j : Fin (n + 1), (c (i, j) : ℝ) * r ^ (j : ℕ) := by
  simp [rowPolynomial, Polynomial.eval₂_finsetSum]

theorem coordinate_height_bound_off_finite_set (f G : BinaryPolynomial2) (hG : G ≠ 0) (k : Fin 2) :
    ∃ (E : Finset ℚ) (K : ℝ) (n : ℕ), 0 ≤ K ∧ ∀ z : ℤ × ℤ, val G z = 0 → val f z ∉ E →
      |((![(z.1 : ℚ), (z.2 : ℚ)] k : ℚ) : ℝ)| ≤ K * (1 + |(val f z : ℝ)|) ^ n := by
  classical
  obtain ⟨n, c, hc, H, hH⟩ := exists_coordinate_relation_mod_curve f G hG k
  obtain ⟨coeffIndex3, hCoeffWitness⟩ := Function.ne_iff.1 hc
  have hS : (Finset.univ.filter fun i => rowPolynomial c i ≠ 0).Nonempty := by
    refine ⟨coeffIndex3.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hCoeffWitness ?_⟩⟩
    simpa [coeff_auxiliary_polynomial] using congrArg (fun p => p.coeff coeffIndex3.2) h0
  obtain ⟨d, hDMax⟩ : ∃ d, d = (Finset.univ.filter fun i => rowPolynomial c i ≠ 0).max' hS :=
    ⟨_, rfl⟩
  have hd : rowPolynomial c d ≠ 0 := by
    rw [hDMax]
    exact (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2
  have hgt : ∀ i, d < i → rowPolynomial c i = 0 := by
    intro i hi
    by_contra h
    refine absurd (Finset.le_max' _ i ?_) (not_le.2 (hDMax ▸ hi))
    simp [h]
  obtain ⟨R₀, ε, hε, hR₀⟩ := abs_eval_bounded_below_at_infinity _ hd
  obtain ⟨D, hD, hden⟩ := exists_common_denominator_val f
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨(Finset.Icc (-⌈R₀ * D⌉) ⌈R₀ * D⌉).image (fun s : ℤ => (s : ℚ) / D),
    1 + (∑ ij, |(c ij : ℝ)|) / ε, n, by positivity, fun z hz hE => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = val f z := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ![(z.1 : ℚ), (z.2 : ℚ)] k := ⟨_, rfl⟩
  rw [← hr] at hE ⊢
  rw [← hx]
  have hIdentity : R₀ ≤ |(r : ℝ)| := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hs⟩ := hden z
    apply hE
    refine Finset.mem_image.2 ⟨s, Finset.mem_Icc.2 ?_, by rw [hr, hs]⟩
    have hrs : (r : ℝ) = s / D := by rw [hr, hs]; push_cast; ring
    rw [hrs, abs_div, abs_of_pos hD', div_lt_iff₀ hD'] at hlt
    have h2 := abs_lt.1 (hlt.trans_le (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2.1.le, by exact_mod_cast h2.2.le⟩
  have h0 : ∑ ij : Fin (n + 1) × Fin (n + 1), c ij * (x ^ (ij.1 : ℕ) * r ^ (ij.2 : ℕ)) = 0 := by
    have h1 : val (∑ ij, c ij • (X k ^ (ij.1 : ℕ) * f ^ (ij.2 : ℕ))) z = 0 := by
      rw [hH]
      simp only [val, ev, map_mul] at hz ⊢
      rw [hz, zero_mul]
    rw [← h1, hx, hr]
    simp [val, ev, map_sum, smul_eval]
  set b : Fin (n + 1) → ℝ := fun i => (rowPolynomial c i).eval₂ (Rat.castHom ℝ) (r : ℝ) with hb
  have hrel : ∑ i, b i * (x : ℝ) ^ (i : ℕ) = 0 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h0
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_zero] at this
    rw [← this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]
    simp only [eval_auxiliary_polynomial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBounded3 : ε ≤ |b d| := hR₀ _ hIdentity
  have hCauchy2 := root_abs_le_coeff_sum_ratio b d (x : ℝ) (fun h => by
    rw [h, abs_zero] at hBounded3
    linarith) (fun i hi => by simp [hb, hgt i hi]) hrel
  set T : ℝ := 1 + |(r : ℝ)| with hT
  have hT1 : 1 ≤ T := by
    have := abs_nonneg (r : ℝ)
    linarith
  have hsum : ∑ i, |b i| ≤ (∑ ij, |(c ij : ℝ)|) * T ^ n := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hb, eval_auxiliary_polynomial, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_pow]
    gcongr
    calc |(r : ℝ)| ^ (j : ℕ) ≤ T ^ (j : ℕ) := by
          gcongr
          linarith
      _ ≤ T ^ n := pow_le_pow_right₀ hT1 (Nat.lt_succ_iff.1 j.isLt)
  have hTPow2 : 1 ≤ T ^ n := one_le_pow₀ hT1
  have hK : 0 ≤ ∑ ij, |(c ij : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq : (∑ i, |b i|) / |b d| ≤ (∑ ij, |(c ij : ℝ)|) * T ^ n / ε := by
    calc (∑ i, |b i|) / |b d| ≤ (∑ i, |b i|) / ε :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hε hBounded3
      _ ≤ _ := by gcongr
  have : (∑ ij, |(c ij : ℝ)|) * T ^ n / ε = (∑ ij, |(c ij : ℝ)|) / ε * T ^ n := by ring
  rw [add_mul, one_mul]
  linarith

end CurveHeightBounds

theorem curve_height_bound : CurveHeightBound := by
  intro f G hG
  obtain ⟨E₀, K₀, n₀, hK₀, h₀⟩ := CurveHeightBounds.coordinate_height_bound_off_finite_set f G hG.ne_zero 0
  obtain ⟨E₁, K₁, n₁, hK₁, h₁⟩ := CurveHeightBounds.coordinate_height_bound_off_finite_set f G hG.ne_zero 1
  refine ⟨E₀ ∪ E₁, 1 + K₀ + K₁, n₀ + n₁, fun z hz hE => ?_⟩
  rw [Finset.mem_union, not_or] at hE
  have a₀ := h₀ z hz hE.1
  have a₁ := h₁ z hz hE.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_intCast] at a₀ a₁
  have hT : 1 ≤ 1 + |(val f z : ℝ)| := by
    have := abs_nonneg (val f z : ℝ)
    linarith
  have p₀ : (1 + |(val f z : ℝ)|) ^ n₀ ≤ (1 + |(val f z : ℝ)|) ^ (n₀ + n₁) :=
    pow_le_pow_right₀ hT (Nat.le_add_right _ _)
  have p₁ : (1 + |(val f z : ℝ)|) ^ n₁ ≤ (1 + |(val f z : ℝ)|) ^ (n₀ + n₁) :=
    pow_le_pow_right₀ hT (Nat.le_add_left _ _)
  have p : 1 ≤ (1 + |(val f z : ℝ)|) ^ (n₀ + n₁) := one_le_pow₀ hT
  unfold budget
  nlinarith

end ArithmeticCore.Deduction2.BinaryValues2
