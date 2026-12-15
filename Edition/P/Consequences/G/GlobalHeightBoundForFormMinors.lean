/- Reading edition
Combines tangent minor height bounds with estimates for coefficient contributions across
all places to bound logarithmic form minors with a boundary correction.
-/

module
public import P.Consequences.L.LocalComparisonOfLogarithmicMinors
public import P.Consequences.L.LocalHeightAndBoundaryEstimates
public import P.Consequences.T.TangentMinorHeightAssembly
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta GeneratedCotangent2 GeneratedCotangent2.LocalHeightEstimates

private theorem finite_mul_support_max_one_place {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem one_le_infinite_place_factor (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem sum_log_place_factors_le {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have hNonneg : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hExpFactor : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos hNonneg
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have hLogA : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos hNonneg hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul hNonneg.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [hLogA]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (finite_mul_support_max_one_place θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst hFinrankNonneg
  have hScaledSumLe2 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem form_minor_height_of_tangent_bound {G : ℕ → ℕ} (hFApplied : TangentMinorHeightBound G (growthValue G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {Index3 : Type} [Fintype Index3]
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) (hD : LogCotangent2.DataOfSize2 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzOne2 : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsRegularSystemAt T polys5 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (indexedWittVariables : Fin (r + 1) → ι) (thetaParam : ι) (hxc : ∀ l, x (indexedWittVariables l) = z l) (hxSpec9 : x thetaParam = algebraMap k F θ)
    (hcov : ∀ i, i = thetaParam ∨ ∃ l, i = indexedWittVariables l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (hWitness : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (polys5 i)) = 0)
    (hVZero : ∀ s, ArithmeticCore.Specialization16.IsTangentData ρ z (fun l => v s (indexedWittVariables l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν I₀ ≠ 0)
    (hBelowFind : ¬ Exceptional2 (G (Vojta.boxParameterBound G m)) fun t : T => x t) :
    logHeight (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν) ≤
      1 / ((Vojta.boxParameterBound G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        growthValue G (Vojta.boxParameterBound G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.boundaryCount2 z := by
  classical
  have hr : r + 1 ≤ m := hD.Interface.r_succ_le_size.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    exists_tangent_log_minor_bound ω hD z o hzOne2 ho hz T x indexedWittVariables v hVZero ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    exists_tangent_log_minor_bound ω hD z o hzOne2 ho hz T x indexedWittVariables v hVZero ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := finite_mul_support_max_one_place (algebraMap k F θ)
  have hPIn := log_height_le_of_local_estimates (evaluatedCotangentMinor ω.Interface z o v indexedWittVariables ν) I₀ hI₀
    (tangentLogMinor (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z)) (fun J t => ratioExtensionPoint T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => one_le_infinite_place_factor r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at hPIn
  have hBounded3 := sum_log_norm_le_boundary_count ω z o hzOne2 ho
    (fun w : FinitePlace F => ∃ t, w (ratioExtensionPoint T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ Vojta.boxParameterBound G m := by
    unfold Vojta.boxParameterBound
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (Vojta.tripleGrowthOfTower G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hCardE : Fintype.card (T ⊕ RatioExtensionIndex ι T r) ≤ Vojta.boxParameterBound G m := by
    rw [card_ratio_extension_variables T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold Vojta.boxParameterBound
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (Vojta.tripleGrowthOfTower G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases hFApplied (Vojta.boxParameterBound G m) T (RatioExtensionIndex ι T r) (ratioExtensionEquations T polys5 indexedWittVariables z) hCardE
      (fun i => (ratio_extension_equation_bounded T polys5 hm indexedWittVariables z i).mono hsize) F (ratioExtensionPoint T x z)
      (ratioExtensionTangent T v indexedWittVariables z) (ratio_extension_is_tangent T polys5 x hx indexedWittVariables z hxc v hv1 hWitness) with hex | hfr
  · exact (hBelowFind hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := sum_logHeight_chartCoords_le T x z indexedWittVariables thetaParam hxc hcov hr
  rw [hxSpec9] at hE
  have hEPrime := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((Vojta.boxParameterBound G m : ℝ) + 1))
  have hS := sum_log_place_factors_le hr hn hgm (algebraMap k F θ)
  linarith

end ArithmeticResults.LogCotangent2.LocalHeightEstimates
