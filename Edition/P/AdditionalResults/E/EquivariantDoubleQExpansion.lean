/- Reading edition
Constructs a double q-expansion of the modular ratio by factoring out a truncated series
and proves cyclotomic equivariance of the remaining power series.
-/

module

public import P.AdditionalResults.E.EquivariantCyclotomicTailSeries
public import P.Consequences.B.BivariateModularJDifferenceExpansionPart2
public import P.AdditionalResults.D.DiscriminantProductsAndLevelWeights

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail
    exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

section Sums

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {x y v w : ℂ} {S T : MvPowerSeries (Fin 2) R}

private def PowerSeriesHasSumAt (φ : R →+* ℂ) (x y : ℂ) (S : MvPowerSeries (Fin 2) R) (v : ℂ) : Prop :=
  HasSum (fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e S) * x ^ e 0 * y ^ e 1) v

private lemma hasSum_mul_antidiagonal {K : Type*} [RCLike K] {f g : (Fin 2 →₀ ℕ) → K} {a b : K}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun e => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) (a * b) := by
  have hf' : Summable fun e => ‖f e‖ := summable_norm_iff.mpr hf.summable
  have hg' : Summable fun e => ‖g e‖ := summable_norm_iff.mpr hg.summable
  have h : Summable fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf' hg'
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Fin 2 →₀ ℕ)).hasSum_iff.mpr
    (HasSum.mul hf hg h)
  exact h1.sigma fun e =>
    Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) (fun z => f z.1 * g z.2)

private lemma PowerSeriesHasSumAt.monomial_eval (d : Fin 2 →₀ ℕ) (r : R) :
    PowerSeriesHasSumAt φ x y (MvPowerSeries.monomial d r) (φ r * x ^ d 0 * y ^ d 1) := by
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ =>
    φ (MvPowerSeries.coeff e (MvPowerSeries.monomial d r)) * x ^ e 0 * y ^ e 1) d
    (fun e he => by simp [MvPowerSeries.coeff_monomial_ne he])
  simpa [PowerSeriesHasSumAt] using h

private lemma PowerSeriesHasSumAt.const (r : R) : PowerSeriesHasSumAt φ x y (MvPowerSeries.C r) (φ r) := by
  simpa using PowerSeriesHasSumAt.monomial_eval (φ := φ) (x := x) (y := y) 0 r

private lemma PowerSeriesHasSumAt.one_eval : PowerSeriesHasSumAt φ x y 1 1 := by
  simpa using PowerSeriesHasSumAt.const (φ := φ) (x := x) (y := y) 1

private lemma PowerSeriesHasSumAt.X_zero : PowerSeriesHasSumAt φ x y (MvPowerSeries.X 0) x := by
  simpa [← MvPowerSeries.X_def] using
    PowerSeriesHasSumAt.monomial_eval (φ := φ) (x := x) (y := y) (Finsupp.single 0 1) 1

private lemma PowerSeriesHasSumAt.X_one : PowerSeriesHasSumAt φ x y (MvPowerSeries.X 1) y := by
  simpa [← MvPowerSeries.X_def] using
    PowerSeriesHasSumAt.monomial_eval (φ := φ) (x := x) (y := y) (Finsupp.single 1 1) 1

private lemma PowerSeriesHasSumAt.sub2 (hS : PowerSeriesHasSumAt φ x y S v) (hT : PowerSeriesHasSumAt φ x y T w) :
    PowerSeriesHasSumAt φ x y (S - T) (v - w) := by
  simpa [PowerSeriesHasSumAt, sub_mul] using HasSum.sub hS hT

private lemma PowerSeriesHasSumAt.finset_sum19 {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, PowerSeriesHasSumAt φ x y (S i) (v i)) : PowerSeriesHasSumAt φ x y (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  simpa [PowerSeriesHasSumAt, Finset.sum_mul] using hasSum_sum h

private lemma PowerSeriesHasSumAt.mul (hS : PowerSeriesHasSumAt φ x y S v) (hT : PowerSeriesHasSumAt φ x y T w) :
    PowerSeriesHasSumAt φ x y (S * T) (v * w) := by
  convert hasSum_mul_antidiagonal hS hT using 1
  unfold PowerSeriesHasSumAt
  congr! 2 with e
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← hz, map_mul]
  simp only [Finsupp.add_apply]
  ring

private lemma PowerSeriesHasSumAt.pow (hS : PowerSeriesHasSumAt φ x y S v) (n : ℕ) : PowerSeriesHasSumAt φ x y (S ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using PowerSeriesHasSumAt.one_eval
  | succ n ih => simpa only [pow_succ] using ih.mul hS

private lemma PowerSeriesHasSumAt.finset_prod9 {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, PowerSeriesHasSumAt φ x y (S i) (v i)) : PowerSeriesHasSumAt φ x y (∏ i ∈ s, S i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PowerSeriesHasSumAt.one_eval
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma PowerSeriesHasSumAt.map_int {S : MvPowerSeries (Fin 2) ℤ}
    (h : PowerSeriesHasSumAt (Int.castRingHom ℂ) x y S v) :
    PowerSeriesHasSumAt φ x y (MvPowerSeries.map (Int.castRingHom R) S) v := by
  simpa [PowerSeriesHasSumAt] using h

private noncomputable def extendSeries {ι : Type*} (g : ι → (Fin 2 →₀ ℕ)) (a : ι → R) :
    MvPowerSeries (Fin 2) R :=
  Function.extend g a 0

private lemma PowerSeriesHasSumAt.of_hasSum_injective {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    {a : ι → R} (h : HasSum (fun i => φ (a i) * x ^ g i 0 * y ^ g i 1) v) :
    PowerSeriesHasSumAt φ x y (extendSeries g a) v := by
  refine (hg.hasSum_iff fun e he => ?_).mp ?_
  · have h0 : MvPowerSeries.coeff e (extendSeries g a) = 0 :=
      Function.extend_apply' _ _ _ fun h' => he h'
    simp [h0]
  · convert h using 2 with i
    have h0 : MvPowerSeries.coeff (g i) (extendSeries g a) = a i := hg.extend_apply _ _ _
    simp [h0]

private lemma map_extendSeries {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    (a : ι → R) (σ : R →+* R) :
    MvPowerSeries.map σ (extendSeries g a) = extendSeries g fun i => σ (a i) := by
  ext e
  rw [MvPowerSeries.coeff_map]
  by_cases he : ∃ i, g i = e
  · obtain ⟨i, rfl⟩ := he
    exact (congrArg σ (hg.extend_apply _ _ _)).trans
      (hg.extend_apply (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) i).symm
  · exact ((congrArg σ (Function.extend_apply' _ _ _ he)).trans (map_zero σ)).trans
      (Function.extend_apply' (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) _ he).symm

private lemma summable_of_recursion {f g : (Fin 2 →₀ ℕ) → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) {M : ℝ} (hM : M ≤ 1 / 2) (hS : HasSum f M)
    (hrec : ∀ e, g e ≤ (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) : Summable g := by
  classical
  have hProduct3 : ∀ d : Fin 2 →₀ ℕ, ∑ e ∈ Finset.Iic d, g e ≤ 2 := by
    intro d
    obtain ⟨g', hg'⟩ : ∃ g' : (Fin 2 →₀ ℕ) → ℝ, ∀ e, g' e = if e ≤ d then g e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ e, 0 ≤ g' e := fun e => by
      rw [hg']
      split_ifs
      exacts [hg e, le_rfl]
    have hs : HasSum g' (∑ e ∈ Finset.Iic d, g' e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [hg', Finset.mem_Iic.not.mp he]
    rw [Finset.sum_congr rfl fun e he => show g' e = g e by simp [hg', Finset.mem_Iic.mp he]] at hs
    have hc := sum_le_hasSum (Finset.Iic d) (fun e _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hf z.1) (hg0 z.2)) (hasSum_mul_antidiagonal hS hs)
    have hc' : ∑ e ∈ Finset.Iic d, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2 ≤
        M * ∑ e ∈ Finset.Iic d, g e := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun e he =>
        Finset.sum_congr rfl fun z hz => ?_) hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      have hz2 : z.2 ≤ d := le_trans (hz ▸ le_add_self) (Finset.mem_Iic.mp he)
      simp [hg', hz2]
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.Iic d) => hrec e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    simp only [Finset.mem_Iic, zero_le, ite_true] at h2
    have h3 : 0 ≤ ∑ e ∈ Finset.Iic d, g e := Finset.sum_nonneg fun e _ => hg e
    nlinarith
  refine summable_of_sum_le hg (c := 2) fun s => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => hg e) (hProduct3 (s.sup id))
  exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) he)

private lemma summable_inv_coeff (hST : S * T = 1) {M : ℝ} (hM : M ≤ 1 / 2)
    (hS : HasSum (fun e : Fin 2 →₀ ℕ =>
      ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖) M) :
    Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  classical
  have hT : T = 1 + (1 - S) * T := by rw [sub_mul, hST]; ring
  refine Summable.of_norm (summable_of_recursion (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hM hS fun e => ?_)
  have he : φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 = (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e,
        (φ (MvPowerSeries.coeff z.1 (1 - S)) * x ^ z.1 0 * y ^ z.1 1) *
          (φ (MvPowerSeries.coeff z.2 T) * x ^ z.2 0 * y ^ z.2 1) := by
    conv_lhs => rw [hT, map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_mul, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · rw [MvPowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [← hz, map_mul]
      simp only [Finsupp.add_apply]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => norm_mul _ _

private lemma exists_radius_summable (hST : S * T = 1) (h1 : MvPowerSeries.constantCoeff S = 1)
    {z : ℂ} (hz : z ≠ 0) (hS : PowerSeriesHasSumAt φ z z S v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw := (summable_norm_iff.mpr (PowerSeriesHasSumAt.one_eval.sub2 hS).summable).hasSum
  set M := ∑' e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hLeOne : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  refine ⟨ε * ‖z‖, by positivity, fun x y hx hy => ?_⟩
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖ ≤
      ε * ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖ := by
    intro e
    by_cases he : e = 0
    · simp [he, h1]
    have hn : e 0 + e 1 ≠ 0 := fun h => he (by
      ext i
      fin_cases i <;> simp <;> omega)
    have hPowBound8 : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε0.le hLeOne hn
    simp only [norm_mul, norm_pow]
    calc _ ≤ ‖φ (MvPowerSeries.coeff e (1 - S))‖ * (ε * ‖z‖) ^ e 0 * (ε * ‖z‖) ^ e 1 := by gcongr
      _ = ε ^ (e 0 + e 1) * (‖φ (MvPowerSeries.coeff e (1 - S))‖ * ‖z‖ ^ e 0 * ‖z‖ ^ e 1) := by
        ring
      _ ≤ _ := by gcongr
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hw.mul_left ε).summable
  refine summable_inv_coeff hST ?_ hs.hasSum
  refine (hasSum_le hle hs.hasSum (hw.mul_left ε)).trans ?_
  rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Sums

private lemma qParam_one_eq_pow2 (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma exists_im_qParam_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
  refine ⟨-Real.log δ / (2 * π), fun τ hτ => ?_⟩
  rw [norm_qParam, ← Real.exp_log hδ, Real.exp_le_exp, div_one]
  rw [div_lt_iff₀ (by positivity)] at hτ
  simp only [UpperHalfPlane.coe_im]
  linarith

private lemma exists_difference_series (p : ℕ) [Fact p.Prime] :
    ∃ (B : ℕ → MvPowerSeries (Fin 2) ℤ) (Y : ℝ), ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modularJ τ₁ ≠ modularJ τ₂ → ∀ a, p ∣ a → PowerSeriesHasSumAt (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
        ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modularJ τ₁ - modularJ τ₂))) := by
  obtain ⟨u, hu1, hu⟩ := exists_j_difference_expansion
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinv : u * MvPowerSeries.invOfUnit u 1 = 1 := MvPowerSeries.mul_invOfUnit u 1 hu1
  obtain ⟨v₀, hv₀, -⟩ := hu I I
  obtain ⟨δ, hδ, hsum⟩ := exists_radius_summable (φ := Int.castRingHom ℂ) hinv hu1
    (Complex.exp_ne_zero _) hv₀
  obtain ⟨Y, hY⟩ := exists_im_qParam_small hδ
  refine ⟨fun a => (∑ i ∈ Finset.range (a / p),
      (MvPowerSeries.X 1 ^ p) ^ i * (MvPowerSeries.X 0 ^ p) ^ (a / p - 1 - i)) *
    extendSeries (fun e : Fin 2 →₀ ℕ => p • e)
      (fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1)), Y,
    fun τ₁ τ₂ h₁ h₂ hj a ha => ?_⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨v, hWitness, hjNe⟩ := hu τ₁ τ₂
  obtain ⟨w, hw⟩ := hsum _ _ (hY τ₁ h₁) (hY τ₂ h₂)
  have hvw : v * w = 1 := by
    have h := PowerSeriesHasSumAt.mul (φ := Int.castRingHom ℂ) hWitness hw
    rw [hinv] at h
    exact HasSum.unique h PowerSeriesHasSumAt.one_eval
  rw [qParam_one_eq_pow2 (p := p), qParam_one_eq_pow2 (p := p)] at hw hjNe
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  generalize qParam p (τ₁ : ℂ) = x at *
  generalize qParam p (τ₂ : ℂ) = y at *
  have hW := PowerSeriesHasSumAt.of_hasSum_injective (φ := Int.castRingHom ℂ) (x := x) (y := y) (v := w)
    (g := fun e : Fin 2 →₀ ℕ => p • e) (smul_right_injective _ hp)
    (a := fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1))
    (by simpa [pow_mul] using hw)
  have hG := PowerSeriesHasSumAt.finset_sum19 (φ := Int.castRingHom ℂ) (x := x) (y := y) (Finset.range k)
    fun i _ => ((PowerSeriesHasSumAt.X_one.pow p).pow i).mul ((PowerSeriesHasSumAt.X_zero.pow p).pow (k - 1 - i))
  simp only [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
  convert hG.mul hW using 1
  have hNonzero : (x * y) ^ p * (modularJ τ₁ - modularJ τ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hT₁ hT₂)) (sub_ne_zero.mpr hj)
  rw [div_eq_iff hNonzero, mul_pow, hjNe, pow_mul, pow_mul, ← geom_sum₂_mul]
  linear_combination
    -(∑ i ∈ Finset.range k, (y ^ p) ^ i * (x ^ p) ^ (k - 1 - i)) * (y ^ p - x ^ p) * hvw

private lemma IsAdmissibleData.triangularCoeff_nonneg (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ZMod p) : 0 ≤ triangularCoeff c ψ a b d := by
  obtain ⟨-, -, imported_bound_spec⟩ := H
  obtain ⟨-, -, -, hLow4, -, -, mem_closure_int, -⟩ := imported_bound_spec ψ hψ
  unfold triangularCoeff
  rw [← Nat.cast_mul]
  rcases le_or_gt (a * d) m₀ with h | h
  · have h1 := (mem_closure_int (a * d) (upperTriangular a b d) (Nat.mul_pos ha hd) h
      (by simp [upperTriangular, Matrix.det_fin_two])).1
    have h2 : 0 ≤ wt t.1 t.2 ψ (upperTriangular a b d) (a * d : ℕ) := by
      unfold wt
      positivity
    have h3 : (0 : ℝ) ≤ c ψ (-((a * d : ℕ) : ℤ)) (upperTriangular a b d) := le_trans (by positivity) h1
    exact_mod_cast h3
  · exact (hLow4 _ _ (by omega)).ge

private lemma IsAdmissibleData.jExponent_eq_sum (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t) :
    jExponent c ψ m₀ = ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * triangularCoeff c ψ a b d else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨-, -, imported_bound_spec⟩ := H
  obtain ⟨-, -, -, hLow4, -⟩ := imported_bound_spec ψ hψ
  have h1 : ∀ a ∈ Finset.Icc 1 m₀, (∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * triangularCoeff c ψ a b d else 0) =
      if p ∣ a then 24 * c ψ (-(a : ℤ) ^ 2) 0 else 0 := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun d _ hd => by simp [hd.symm]]
    split_ifs with hpa
    · have h0 : upperTriangular (a : ℤ) (0 : ZMod p) a = 0 := by
        have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
        ext i j
        fin_cases i <;> fin_cases j <;> simp [upperTriangular, this]
      simp [hpa, triangularCoeff, h0, sq]
    · simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, jExponent, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => a / p) (fun a ha _ => ?_)
    (fun a ha _ a' ha' _ h => ?_) (fun k hk hkReal => ?_) (fun a ha _ => ?_)
  · obtain ⟨ha, k, rfl⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at ha ⊢
    rw [Nat.mul_div_cancel_left k hp]
    refine ⟨Nat.pos_of_mul_pos_left ha.1, le_trans (Nat.le_mul_of_pos_left k hp) ha.2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, h,
      Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]
  · rw [Finset.mem_Icc] at hk
    refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hk.1, ?_⟩,
      dvd_mul_right _ _⟩, hkReal, Nat.mul_div_cancel_left k hp⟩
    by_contra hlt
    refine hkReal ?_
    rw [hLow4 _ _ ?_, mul_zero]
    have h2 : (m₀ : ℤ) < (p * k : ℕ) := by exact_mod_cast not_le.mp hlt
    nlinarith [Int.natCast_nonneg m₀]
  · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

private lemma IsAdmissibleData.triangularCoeff_conj (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {s : ZMod p} (hs : s ≠ 0) (a d : ℤ) (b : ZMod p) :
    triangularCoeff c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (b * s) d =
      triangularCoeff c ψ a b d := by
  obtain ⟨-, -, imported_bound_spec⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj⟩ := imported_bound_spec ψ hψ
  have h1 : (!![1, 0; 0, s⁻¹] : ModMatrix p) * !![1, 0; 0, s] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h2 : (!![1, 0; 0, s] : ModMatrix p) * !![1, 0; 0, s⁻¹] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h := hconj ⟨_, _, h1, h2⟩ (-(a * d)) (upperTriangular a b d)
  have h3 : (!![1, 0; 0, s⁻¹] : ModMatrix p) * upperTriangular a b d * !![1, 0; 0, s] = upperTriangular a (b * s) d := by
    simp [upperTriangular, mul_comm (s⁻¹), hs]
  unfold triangularCoeff
  rw [← h, ← h3]
  rfl

private lemma IsAdmissibleData.chart_exponents_diagonal_conj (H : IsAdmissibleData t N₀ m₀ c F) (hψ :
    ψ.IsAdmissible13 t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    (cuspOrder k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) + ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)
      (Option.map (· * s) l) = (cuspOrder k c ψ + ext k ψ N₀) l := congrArg₂ (· + ·)
          (H.constantLift_diagonal_conjugation hψ hs k l) (ext_diagonal_conjugation hs k l)

private lemma IsAdmissibleData.secondCuspOrder_conj (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) :
    secondCuspOrder k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀ = secondCuspOrder k c ψ m₀ N₀ := by
  have hDetAux4 := hψ.conj hs
  have h1 : exponentSum2 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ =
      exponentSum2 k c ψ m₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (H.triangularCoeff_conj hψ hs a d b)
  have h2 : jExponent c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = jExponent c ψ m₀ := by
    rw [H.jExponent_eq_sum hDetAux4, H.jExponent_eq_sum hψ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.mulRight₀_apply, H.triangularCoeff_conj hψ hs, mul_eq_zero, hs, or_false]
  have h3 := chartOrder_eq_of_reindex_mul hs (H.chart_exponents_diagonal_conj hψ hs k)
  rw [secondCuspOrder, secondCuspOrder, h1, h2, h3]

private noncomputable def diagonalProduct (B : ℕ → MvPowerSeries (Fin 2) ℤ) (c : CoeffFamily p)
    (ψ : LevelSubspace p) (m₀ : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then B a ^ (24 * triangularCoeff c ψ a b d).toNat else 1

private lemma IsAdmissibleData.diagonalProduct_conj (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {s : ZMod p} (hs : s ≠ 0) (B : ℕ → MvPowerSeries (Fin 2) ℤ) :
    diagonalProduct B c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = diagonalProduct B c ψ m₀ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  rw [← Equiv.prod_comp (Equiv.mulRight₀ s hs)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply, H.triangularCoeff_conj hψ hs, mul_eq_zero, hs, or_false]

private lemma zpow_finset_sum2 {ι : Type*} (s : Finset ι) {J : ℂ} (hIndexJ : J ≠ 0) (n : ι → ℤ) :
    J ^ (∑ i ∈ s, n i) = ∏ i ∈ s, J ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hIndexJ, ih]

private lemma IsAdmissibleData.hasExpansion_product (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.IsAdmissible13 t)
    {B : ℕ → MvPowerSeries (Fin 2) ℤ} {τ₁ τ₂ : ℍ} {J : ℂ} (hIndexJ : J ≠ 0)
    (hB : ∀ a, p ∣ a → PowerSeriesHasSumAt (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
      ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) / J)) :
    PowerSeriesHasSumAt (cyclotomicIntegers p).subtype (qParam p τ₁) (qParam p τ₂)
      (truncatedSeries c ψ m₀ * MvPowerSeries.map (Int.castRingHom _) (diagonalProduct B c ψ m₀))
      (finiteProduct c ψ m₀ τ₁ τ₂ ^ 24 / J ^ jExponent c ψ m₀) := by
  rw [H.jExponent_eq_sum hψ, finiteProduct, truncatedSeries, diagonalProduct]
  simp only [zpow_finset_sum2 _ hIndexJ, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine PowerSeriesHasSumAt.finset_prod9 _ fun a ha => PowerSeriesHasSumAt.finset_prod9 _ fun d hd =>
      PowerSeriesHasSumAt.finset_prod9 _ fun b _ => ?_
  have h0 := H.triangularCoeff_nonneg hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : (24 * (n : ℤ)).toNat = n * 24 := by omega
  rw [hn, hn', zpow_natCast, ← pow_mul]
  split_ifs with h
  · obtain ⟨rfl, hpa, rfl⟩ := h
    have h1 : J ^ (24 * (n : ℤ)) = J ^ (n * 24) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    rw [one_mul, h1, ← div_pow, AddChar.map_zero_eq_one, one_mul]
    exact ((hB a hpa).pow _).map_int
  · have h1 : (cyclotomicIntegers p).subtype (zetaP p ^ b.val) = ZMod.stdAddChar b := by
      rw [map_pow]
      change ZMod.stdAddChar (1 : ZMod p) ^ b.val = _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [map_one, mul_one, zpow_zero, div_one, ← h1]
    exact ((PowerSeriesHasSumAt.X_one.pow d).sub2 ((PowerSeriesHasSumAt.const _).mul (PowerSeriesHasSumAt.X_zero.pow a))).pow _

omit [Fact p.Prime] in
private lemma zpow_rearrange {T : ℂ} (hT : T ≠ 0) {A : ℕ} {α e o : ℤ}
    (h : 24 * α - o - p * e ≤ A) :
    T ^ (A - (24 * α - o - p * e)).toNat * T ^ (-o) =
      T ^ A * (T ^ (-α)) ^ 24 * (T ^ p) ^ e := by
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  push_cast
  ring

private lemma modularRatio_decomp {A : ℕ} (hA : ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) (τ₁ τ₂ : ℍ) :
    (qParam p τ₁ * qParam p τ₂) ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂ =
      finiteProduct c ψ m₀ τ₁ τ₂ ^ 24 /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modularJ τ₁ - modularJ τ₂)) ^ jExponent c ψ m₀ *
        ((p : ℂ) ^ (12 * cuspOrder 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
          qParam p τ₁ ^ (A - secondCuspOrder 0 c ψ m₀ N₀).toNat *
          qParam p τ₂ ^ (A - secondCuspOrder 1 c ψ m₀ N₀).toNat) *
        Complex.exp (24 * logTail c ψ τ₁ τ₂) *
        (qParam p τ₁ ^ (-discriminantProductOrder (cuspOrder 0 c ψ + ext 0 ψ N₀)) * discriminantRatioProduct
            (cuspOrder 0 c ψ + ext 0 ψ N₀) τ₁ *
          (qParam p τ₂ ^ (-discriminantProductOrder (cuspOrder 1 c ψ + ext 1 ψ N₀)) * discriminantRatioProduct
              (cuspOrder 1 c ψ + ext 1 ψ N₀) τ₂)) := by
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have k₁ := eq_div_of_mul_eq (zpow_ne_zero (jExponent c ψ m₀) (pow_ne_zero p hT₁))
    (zpow_rearrange hT₁ (hA 0)).symm
  have k₂ := eq_div_of_mul_eq (zpow_ne_zero (jExponent c ψ m₀) (pow_ne_zero p hT₂))
    (zpow_rearrange hT₂ (hA 1)).symm
  have hExp : Complex.exp (24 * logTail c ψ τ₁ τ₂) = Complex.exp (logTail c ψ τ₁ τ₂) ^ 24 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat]
  rw [modularRatio, normalizedProduct, hExp, secondCuspOrder, secondCuspOrder, mul_pow (qParam p (τ₁ : ℂ)) _ p, mul_zpow,
    mul_zpow, scaledDiscriminantProduct, scaledDiscriminantProduct]
  simp only [mul_div_assoc, mul_pow]
  generalize (qParam p (τ₁ : ℂ) ^ p) ^ jExponent c ψ m₀ = a₁ at *
  generalize (qParam p (τ₂ : ℂ) ^ p) ^ jExponent c ψ m₀ = a₂ at *
  generalize (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ = a₃
  generalize discriminantRatioProduct (cuspOrder 0 c ψ + ext 0 ψ N₀) τ₁ = b₁
  generalize discriminantRatioProduct (cuspOrder 1 c ψ + ext 1 ψ N₀) τ₂ = b₂
  linear_combination ((p : ℂ) ^ (12 * cuspOrder 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
    finiteProduct c ψ m₀ τ₁ τ₂ ^ 24 * Complex.exp (logTail c ψ τ₁ τ₂) ^ 24 * b₁ * b₂ / a₃) *
    congr($k₁ * $k₂)

theorem IsAdmissibleData.exists_galois_series (H : IsAdmissibleData t N₀ m₀ c F) (_ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) :
    ∃ G : LevelSubspace p → MvPowerSeries (Fin 2) (cyclotomicIntegers p),
      (∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) (truncatedSeries c ψ m₀ * G ψ)) ∧
      ∀ (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (s : ZMod p), s ≠ 0 →
        σ (zetaP p) = zetaP p ^ s.val → ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t →
          MvPowerSeries.map σ.toRingHom (G ψ) = G (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  obtain ⟨P, hP, hSigmaAction3⟩ := H.exists_equivariant_exp_tail_series
  obtain ⟨V, hV, hVSpec12⟩ := exists_equivariant_chart_series (p := p)
  obtain ⟨B, Y, hB⟩ := exists_difference_series p
  refine ⟨fun ψ => MvPowerSeries.map (Int.castRingHom _) (diagonalProduct B c ψ m₀) *
      MvPowerSeries.map (Int.castRingHom _)
        (MvPowerSeries.C ((p : ℤ) ^ (12 * cuspOrder 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none)) *
          MvPowerSeries.X 0 ^ (A - secondCuspOrder 0 c ψ m₀ N₀).toNat *
          MvPowerSeries.X 1 ^ (A - secondCuspOrder 1 c ψ m₀ N₀).toNat) * P ψ *
      (extendSeries (Finsupp.single 0) (fun n => PowerSeries.coeff n (V (cuspOrder 0 c ψ + ext 0 ψ N₀))) *
        extendSeries (Finsupp.single 1) (fun n => PowerSeries.coeff n (V (cuspOrder 1 c ψ + ext 1 ψ N₀)))),
    fun ψ hψ => ?_, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨-, Y', hY'⟩ := hP ψ hψ
    refine ⟨max Y Y', fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    rw [max_lt_iff] at h₁ h₂
    have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hj' : modularJ τ₁ - modularJ τ₂ ≠ 0 := sub_ne_zero.mpr hj
    have e₁ := H.hasExpansion_product hψ (mul_ne_zero (pow_ne_zero p (mul_ne_zero hT₁ hT₂)) hj')
      (hB τ₁ τ₂ h₁.1 h₂.1 hj)
    have e₂ := (((PowerSeriesHasSumAt.const (x := qParam p τ₁) (y := qParam p τ₂)
      ((p : ℤ) ^ (12 * cuspOrder 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none))).mul
      (PowerSeriesHasSumAt.X_zero.pow (A - secondCuspOrder 0 c ψ m₀ N₀).toNat)).mul
      (PowerSeriesHasSumAt.X_one.pow (A - secondCuspOrder 1 c ψ m₀ N₀).toNat)).map_int
      (φ := (cyclotomicIntegers p).subtype)
    have e₃ : PowerSeriesHasSumAt (cyclotomicIntegers p).subtype _ _ (P ψ) _ := hY' τ₁ τ₂ h₁.2 h₂.2
    have e₄ := PowerSeriesHasSumAt.of_hasSum_injective (φ := (cyclotomicIntegers p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (0 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (cuspOrder 0 c ψ + ext 0 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₁)
    have e₅ := PowerSeriesHasSumAt.of_hasSum_injective (φ := (cyclotomicIntegers p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (1 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (cuspOrder 1 c ψ + ext 1 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₂)
    have e := ((e₁.mul e₂).mul e₃).mul (e₄.mul e₅)
    simp only [mul_assoc (truncatedSeries c ψ m₀)] at e
    rw [modularRatio_decomp (hA ψ hψ)]
    rw [map_pow (Int.castRingHom ℂ), map_natCast] at e
    exact e
  · have hint : ∀ S : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.map σ.toRingHom
        (MvPowerSeries.map (Int.castRingHom (cyclotomicIntegers p)) S) =
        MvPowerSeries.map (Int.castRingHom (cyclotomicIntegers p)) S := fun S => by
      ext e
      simp
    have hVc : ∀ k, (fun n => σ.toRingHom (PowerSeries.coeff n (V (cuspOrder k c ψ + ext k ψ N₀)))) =
        fun n => PowerSeries.coeff n (V (cuspOrder k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) +
          ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)) := fun k => by
      funext n
      rw [← hVSpec12 σ s hs hσ _ _ (H.chart_exponents_diagonal_conj hψ hs k), PowerSeries.coeff_map]
    rw [map_mul, map_mul, map_mul, hint, hint, hSigmaAction3 σ s hs hσ ψ hψ,
      map_mul (MvPowerSeries.map σ.toRingHom),
      map_extendSeries (Finsupp.single_injective _), map_extendSeries (Finsupp.single_injective _),
      hVc, hVc]
    simp only [H.secondCuspOrder_conj hψ hs, H.diagonalProduct_conj hψ hs, show cuspOrder 0 c _ none =
        _ from H.constantLift_diagonal_conjugation hψ hs 0 none,
      fun k => show ext k _ N₀ none = _ from ext_diagonal_conjugation (ψ := ψ) hs k none]

end LargeGaloisImages.E
