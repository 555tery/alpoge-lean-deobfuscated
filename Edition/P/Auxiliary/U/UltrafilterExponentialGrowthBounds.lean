/- Reading edition
Defines asymptotic comparison along a divergent ultrafilter scale and proves exponential
growth bounds for rational approximations, scalars and matrices under algebraic
operations.
-/

module

public import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

structure UltrafilterScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  first_supplement_of_conjugation : Tendsto u 𝒰 atTop

def rationalExp (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace AsymptoticFamilies

theorem ceil_exp_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem rational_exp_pos (u ϑ : ℝ) : 0 < rationalExp u ϑ := by
  unfold rationalExp
  split_ifs
  exacts [ceil_exp_pos _, inv_pos.2 (ceil_exp_pos _)]

theorem abs_log_ceil_exp_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem abs_log_rational_exp_sub_le {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (rationalExp u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold rationalExp
  split_ifs with h
  · simpa using abs_log_ceil_exp_sub_le (mul_nonneg h hu)
  · have := abs_log_ceil_exp_sub_le (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : UltrafilterScale}

theorem eventually_scale_pos (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
    σ.first_supplement_of_conjugation.eventually_gt_atTop 0

theorem eventually_const_le_mul_scale (σ : UltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.first_supplement_of_conjugation.const_mul_atTop hε).eventually_ge_atTop C

def AsymptoticLE (σ : UltrafilterScale) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section AsymptoticLE
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem AsymptoticLE.of_const_mul_error {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    AsymptoticLE σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hIndexJ => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hIndexJ

theorem AsymptoticLE.trans (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g h) : AsymptoticLE σ f h :=
  .of_const_mul_error two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem AsymptoticLE.eventually_div_le_add (H : AsymptoticLE σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_scale_pos σ] with J hIndexJ pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem AsymptoticLE.normalized_volume_limit_le (H : AsymptoticLE σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.eventually_div_le_add hε)

theorem tendsto_div_of_asymptotic_bounds (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g h) (hf : Tendsto (fun J =>
    f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_ultrafilterLimit_of_bounded σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.eventually_div_le_add one_pos, h₂.eventually_div_le_add one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_div_of_mutual_bounds (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_div_of_asymptotic_bounds h₁ h₂ hf hf
  rwa [le_antisymm (h₁.normalized_volume_limit_le hf hg) (h₂.normalized_volume_limit_le hg hf)]

theorem tendsto_mul_scale_div_scale (σ : UltrafilterScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_scale_pos σ).mono fun _ hIndexJ => (mul_div_cancel_right₀ _ hIndexJ.ne').symm)

theorem tendsto_log_rational_exp_div_scale (σ : UltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rationalExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_div_of_mutual_bounds (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_mul_scale_div_scale σ ϑ) <;>
  filter_upwards [eventually_scale_pos σ, eventually_const_le_mul_scale σ (Real.log 2) hε] with J pos hIndexJ <;>
  linarith [abs_le.1 (abs_log_rational_exp_sub_le pos.le ϑ)]
end AsymptoticLE

def UniformlyBounded (σ : UltrafilterScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section UniformlyBounded
variable {m m' : ℕ → ℕ}

theorem cube_bounded_const (σ : UltrafilterScale) (k : ℕ) : UniformlyBounded σ fun _ => k :=
  ⟨1, eventually_const_le_mul_scale σ _ one_pos⟩

theorem UniformlyBounded.add (h : UniformlyBounded σ m) (h' : UniformlyBounded σ m') : UniformlyBounded σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem UniformlyBounded.sum2 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, UniformlyBounded σ (m i)) :
    UniformlyBounded σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cube_bounded_const σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem mul_error_le_cubic_add_const {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * sizeLogCost m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * sizeLogCost k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sizeLogCost_nonneg k)
    rw [sizeLogCost]
    nlinarith
  · have : (m : ℝ) * sizeLogCost m ≤ k * sizeLogCost k :=
      mul_le_mul (by exact_mod_cast h) (sizeLogCost_mono h) (sizeLogCost_nonneg m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem UniformlyBounded.mul_error_asymptotic_le_zero (h : UniformlyBounded σ m) : AsymptoticLE σ (fun J =>
    m J * sizeLogCost (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .of_const_mul_error (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mul_error_le_cubic_add_const hε
  filter_upwards [h, eventually_scale_pos σ, eventually_const_le_mul_scale σ C hε] with J hIndexJ pos hMulBound
  have := mul_le_mul_of_nonneg_left (hIndexJ.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem UniformlyBounded.eventually_error_le_mul_scale (h : UniformlyBounded σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), sizeLogCost (m J) ≤ ε * σ.u J := by
  filter_upwards [h.mul_error_asymptotic_le_zero ε hε] with J hIndexJ
  refine le_trans ?_ (hIndexJ.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, sizeLogCost]
  · exact le_mul_of_one_le_left (sizeLogCost_nonneg _) (by exact_mod_cast pos)

theorem UniformlyBounded.eventually_le_exp (h : UniformlyBounded σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.eventually_error_le_mul_scale hε, eventually_scale_pos σ] with J hIndexJ pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hIndexJ
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end UniformlyBounded

def ScalarExpBound (σ : UltrafilterScale) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def MatrixExpBound (σ : UltrafilterScale) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp ((a + ε) * σ.u J))

section MatrixExpBound
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem eventually_const_le_exp_mul_scale (σ : UltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (eventually_const_le_mul_scale σ C hε).mono fun J hIndexJ => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_half_error_mul_exp_half_error (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem scalar_exp_bound_const (σ : UltrafilterScale) (x : ℚ) : ScalarExpBound σ 0 fun _ => x := fun ε hε => by
  simpa using eventually_const_le_exp_mul_scale σ _ hε

theorem ScalarExpBound.mul (h : ScalarExpBound σ a c) (h' : ScalarExpBound σ b c') : ScalarExpBound σ (a + b) fun J =>
    c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul_exp_half_error]
  gcongr

theorem scalar_exp_bound_of_log_le (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    ScalarExpBound σ a c := fun ε hε => by
  filter_upwards [h, eventually_const_le_mul_scale σ (Real.log 2) hε] with J h hIndexJ
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem scalar_exp_bound_rational_exp (σ : UltrafilterScale) (ϑ : ℝ) : ScalarExpBound σ ϑ fun J => rationalExp (σ.u J) ϑ :=
  scalar_exp_bound_of_log_le (fun _ => rational_exp_pos _ _) <| (eventually_scale_pos σ).mono fun J hIndexJ => by
    linarith [(abs_le.1 (abs_log_rational_exp_sub_le hIndexJ.le ϑ)).2]

theorem scalar_exp_bound_inv_rational_exp (σ : UltrafilterScale) (ϑ : ℝ) : ScalarExpBound σ (-ϑ) fun J => (rationalExp (σ.u J) ϑ)⁻¹ :=
  scalar_exp_bound_of_log_le (fun _ => inv_pos.2 (rational_exp_pos _ _)) <| (eventually_scale_pos σ).mono fun J hIndexJ => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (abs_log_rational_exp_sub_le hIndexJ.le ϑ)).1]

theorem MatrixExpBound.mono (h : MatrixExpBound σ a g) (le : a ≤ b) : MatrixExpBound σ b g := fun ε hε => by
  filter_upwards [h ε hε, eventually_scale_pos σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem matrix_exp_bound_of_eventually_le (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (a *
    σ.u J))) : MatrixExpBound σ a g :=
  fun ε hε => by
    filter_upwards [h, eventually_scale_pos σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem matrix_exp_bound_of_uniform_bound {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : MatrixExpBound σ 0 g := fun ε hε => by
  filter_upwards [eventually_const_le_exp_mul_scale σ C hε] with J hIndexJ k i
  rw [zero_add]
  exact (h J k i).trans hIndexJ

theorem matrix_exp_bound_zero : MatrixExpBound σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem matrix_exp_bound_selection (f : ∀ J, κ J → ι J) : MatrixExpBound σ 0 fun J => selectionMatrix ℚ (f J) :=
  matrix_exp_bound_of_uniform_bound (C := 1) fun J k i => by unfold selectionMatrix; split_ifs <;> simp

theorem matrix_exp_bound_const {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : MatrixExpBound σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact matrix_exp_bound_of_uniform_bound fun _ k i => hC ⟨(k, i), rfl⟩

theorem MatrixExpBound.transpose2 (h : MatrixExpBound σ a g) : MatrixExpBound σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hIndexJ k i => hIndexJ i k

theorem MatrixExpBound.smul (hc : ScalarExpBound σ a c) (h : MatrixExpBound σ b g) : MatrixExpBound σ (a + b) fun J =>
    c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_half_error_mul_exp_half_error]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem MatrixExpBound.add (h : MatrixExpBound σ a g) (h' : MatrixExpBound σ a g') : MatrixExpBound σ a fun J =>
    g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), eventually_const_le_exp_mul_scale σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_half_error_mul_exp_half_error a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem MatrixExpBound.mul [∀ J, Fintype (κ J)] (hCardBound4 : UniformlyBounded σ fun J => Fintype.card (κ J)) {s : ∀ J,
    Matrix (μ J) (κ J) ℚ}
    (hs : MatrixExpBound σ a s) (h : MatrixExpBound σ b g) : MatrixExpBound σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', hCardBound4.eventually_le_exp (half_pos hε)] with J hs h hm k i
  have e := exp_half_error_mul_exp_half_error (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul_exp_half_error]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem MatrixExpBound.from_cols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatrixExpBound σ a g) (h' : MatrixExpBound σ a g') :
    MatrixExpBound σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem MatrixExpBound.sigma2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, MatrixExpBound σ a (g i)) : MatrixExpBound σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hIndexJ k p => hIndexJ p.1 k p.2
end MatrixExpBound

end AsymptoticFamilies
end AuxiliaryTheory
