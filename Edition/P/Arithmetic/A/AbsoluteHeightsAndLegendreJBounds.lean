/- Reading edition
Establishes invariance of normalized logarithmic height under number field embeddings and
derives arithmetic estimates, coefficient bounds from roots and a bound for the Legendre
j-expression.
-/

import P.Arithmetic.G.GoodReductionHeightBoundStatements

namespace ArithmeticCore.GoodReduction2

open NumberField IsDedekindDomain Module Polynomial Real StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

open Height in
private theorem prod_infinite_places_eq_prod_embeddings2 (x : Fin 2 → F) :
    ∏ v : InfinitePlace F, (⨆ i, v (x i)) ^ v.mult = ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

private theorem prod_comp_algebra_map_eq_pow (g : (F →+* ℂ) → ℝ) :
    ∏ φ : K →+* ℂ, g (φ.comp (algebraMap F K)) = (∏ ψ : F →+* ℂ, g ψ) ^ finrank F K := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun φ : K →+* ℂ => φ.comp (algebraMap F K),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun φ hφ => congrArg g (Finset.mem_filter.mp hφ).2, Finset.prod_const]
  congr 1
  let _ : Algebra F ℂ := ψ.toAlgebra
  rw [← AlgHom.card F K ℂ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { φ.1 with commutes' := fun r => DFunLike.congr_fun φ.2 r }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext φ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Height in
private theorem mulHeight_mul_absNorm_span_eq {x : Fin 2 → 𝓞 F} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : F)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : F →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : F)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', prod_infinite_places_eq_prod_embeddings2, mul_assoc, mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

open Height in
private theorem mulHeight_algebraMap3 (z : F) :
    mulHeight₁ (algebraMap F K z) = mulHeight₁ z ^ finrank F K := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
  have prodB : b ≠ 0 := nonZeroDivisors.ne_zero hb
  let x : Fin 2 → 𝓞 F := ![a, b]
  have hx : x ≠ 0 := fun h => prodB (congrFun h 1)
  let y : Fin 2 → 𝓞 K := fun i => algebraMap (𝓞 F) (𝓞 K) (x i)
  have hy : y ≠ 0 := fun h => prodB (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
    ((congrFun h 1).trans (map_zero _).symm))
  have h1 := mulHeight_mul_absNorm_span_eq hx
  have h2 := mulHeight_mul_absNorm_span_eq hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 F) (𝓞 K)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K] at h2
  have h3 := prod_comp_algebra_map_eq_pow (K := K) fun ψ : F →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => prodB (h _ ⟨1, rfl⟩)
  rw [map_div₀, mulHeight₁_div_eq_mulHeight, mulHeight₁_div_eq_mulHeight]
  have ex : ![algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b] = fun i => (x i : F) := by
    ext i; fin_cases i <;> rfl
  have hVecEq : ![algebraMap F K (algebraMap (𝓞 F) F a), algebraMap F K (algebraMap (𝓞 F) F b)] =
      fun i => (y i : K) := by
    ext i; fin_cases i <;> rfl
  rw [ex, hVecEq]
  refine mul_right_cancel₀ (pow_ne_zero (finrank F K) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

private theorem finrank_rat_cast_pos8 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_rat_cast_pos8.le

omit [Algebra F K] in
theorem ht_map3 (φ : F →+* K) (x : F) : ht (φ x) = ht x := by
  let _ : Algebra F K := φ.toAlgebra
  have h : Height.mulHeight₁ (φ x) = _ := mulHeight_algebraMap3 (K := K) x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_rat_cast_pos8
  have hK : (0 : ℝ) < finrank ℚ K := finrank_rat_cast_pos8
  have e : (finrank ℚ F : ℝ) * finrank F K = finrank ℚ K := by
    exact_mod_cast finrank_mul_finrank ℚ F K
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁, h, log_pow,
    div_eq_div_iff hK.ne' hF.ne', ← e]
  ring

theorem ht_neg (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem ht_inv (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

private theorem ht_zero : ht (0 : F) = 0 := by simp [ht]

private theorem ht_one : ht (1 : F) = 0 := by simp [ht]

private theorem ht_sum_le_log_card_add_sum4 {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  have hF : (0 : ℝ) < finrank ℚ F := finrank_rat_cast_pos8
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← Finset.sum_div, div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne', mul_comm]
  exact h

private theorem ht_sub_le7 (x y : F) : ht (x - y) ≤ log 2 + ht x + ht y := by
  have h := ht_sum_le_log_card_add_sum4 Finset.univ ![x, -y]
  simpa [sub_eq_add_neg, ht_neg, add_assoc] using h

theorem ht_natCast_le5 (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_sum_le_log_card_add_sum4 (Finset.range n) fun _ => (1 : F)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ht_one, mul_zero, add_zero] at h
  exact h.trans (log_le_self n.cast_nonneg)

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_rat_cast_pos8.le

theorem ht_sum_le5 {ι : Type} (s : Finset ι) {x : ι → F} {B : ℝ} (h : ∀ i ∈ s, ht (x i) ≤ B) :
    ht (∑ i ∈ s, x i) ≤ s.card * (B + 1) := by
  have h1 := Finset.sum_le_card_nsmul s _ B h
  have h2 : log (s.card : ℝ) ≤ s.card := log_le_self s.card.cast_nonneg
  rw [nsmul_eq_mul] at h1
  linarith [ht_sum_le_log_card_add_sum4 s x]

theorem ht_le_log_of_integral_of_embeddings {x : F} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) :
    ht x ≤ log B := by
  let y : Fin 2 → 𝓞 F := ![⟨x, hx⟩, 1]
  have hy : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have h1 := mulHeight_mul_absNorm_span_eq hy
  have e : Ideal.span (Set.range y) = ⊤ := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, rfl⟩)
  have hVecEq : (fun i => (y i : F)) = ![x, 1] := by
    ext i; fin_cases i <;> rfl
  rw [e, Ideal.absNorm_top, Nat.cast_one, mul_one, hVecEq, ← Height.mulHeight₁_eq_mulHeight] at h1
  have h2 : Height.mulHeight₁ x ≤ B ^ finrank ℚ F := by
    rw [h1, ← Embeddings.card F ℂ, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun φ _ => Real.iSup_nonneg fun _ => norm_nonneg _) fun φ _ =>
      ciSup_le fun i => ?_
    fin_cases i
    · exact h φ
    · simpa [y] using hB
  rw [ht, div_le_iff₀ finrank_rat_cast_pos8, mul_comm, ← log_pow]
  exact log_le_log (Height.mulHeight₁_pos x) h2

private theorem ht_coeff_prod_linear_le {B : ℝ} (hB : 0 ≤ B) (s : Multiset F) (h : ∀ x ∈ s, ht x ≤ B) (i : ℕ) :
    ht ((s.map fun a => X - C a).prod.coeff i) ≤ 2 ^ s.card * (s.card * B + 1) - 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rcases i with _ | i <;> simp [ht_zero, ht_one, coeff_one]
  | cons a s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    have h2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have h3 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ one_le_two
    have h4 : B ≤ 2 ^ s.card * B := le_mul_of_one_le_left hB h3
    have h5 : ht ((X * (s.map fun a => X - C a).prod).coeff i) ≤ 2 ^ s.card * (s.card * B + 1) - 1 := by
      rcases i with _ | i
      · rw [coeff_X_mul_zero, ht_zero]
        exact (ht_nonneg _).trans (ih 0)
      · rw [coeff_X_mul]
        exact ih i
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul, Multiset.card_cons]
    refine (ht_sub_le7 _ _).trans ?_
    have hMulLe69 := ht_mul_le a ((s.map fun a => X - C a).prod.coeff i)
    have h7 := ih i
    push_cast
    rw [pow_succ]
    nlinarith

theorem ht_coeff_le_of_root_bound (hf : f.Monic) (hs : (f.map (algebraMap F K)).Splits) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : K, aeval x f = 0 → ht x ≤ B) (i : ℕ) :
    ht (f.coeff i) ≤ 2 ^ f.natDegree * (f.natDegree * B + 1) := by
  have hm := hf.map (algebraMap F K)
  have h1 := ht_coeff_prod_linear_le hB (f.map (algebraMap F K)).roots (fun x hx => h x (by
    simpa [IsRoot.def, eval_map_algebraMap] using (mem_roots'.1 hx).2)) i
  rw [← hs.eq_prod_roots_of_monic hm, ← hs.natDegree_eq_card_roots, coeff_map, ht_map3,
    hf.natDegree_map] at h1
  linarith

theorem ht_legendre_j_le (x : F) : ht (256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2)) ≤ 6 * ht x + 10 := by
  have hx := ht_nonneg x
  rcases eq_or_ne (x * (1 - x)) 0 with h0 | h0
  · rw [show x ^ 2 * (x - 1) ^ 2 = (x * (1 - x)) ^ 2 by ring, h0, zero_pow two_ne_zero, div_zero, ht_zero]
    linarith
  have e : 256 * (x ^ 2 - x + 1) ^ 3 / (x ^ 2 * (x - 1) ^ 2) =
      (1 - -1) ^ 8 * ((1 - x * (1 - x)) * ((x * (1 - x))⁻¹ - 1) ^ 2) := by
    rw [show x ^ 2 * (x - 1) ^ 2 = (x * (1 - x)) ^ 2 by ring, show x ^ 2 - x + 1 = 1 - x * (1 - x) by ring]
    generalize x * (1 - x) = u at h0
    field_simp
    ring
  have h1 := ht_sub_le7 1 x
  have h2 := ht_mul_le x (1 - x)
  generalize x * (1 - x) = u at e h2
  have h3 := ht_sub_le7 1 u
  have h4 := ht_sub_le7 u⁻¹ 1
  have h5 := ht_sub_le7 (1 : F) (-1)
  have hMulLe69 := ht_mul_le (1 - u) ((u⁻¹ - 1) ^ 2)
  have h7 := ht_mul_le ((1 - -1) ^ 8) ((1 - u) * (u⁻¹ - 1) ^ 2)
  simp only [ht_pow, ht_inv, ht_neg, ht_one, Nat.cast_ofNat] at h1 h3 h4 h5 hMulLe69 h7
  have hAuxBound : log 2 ≤ 7 / 10 := by linarith [log_two_lt_d9]
  rw [e]
  generalize u⁻¹ = w at h4 hMulLe69 h7 ⊢
  generalize (1 : F) - -1 = t at h5 h7 ⊢
  linarith

end ArithmeticCore.GoodReduction2
