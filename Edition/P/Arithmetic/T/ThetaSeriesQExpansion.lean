/- Reading edition
Expresses ternary theta components as convergent sums over lattice vectors, bounds terms
by Gaussian exponentials, groups vectors by norm, and derives a q-expansion whose constant
term counts vectors.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Real Matrix UpperHalfPlane Function.Periodic

namespace ThetaQExpansion

theorem summable_prod_fin2 (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (summable_prod_fin2 g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem summable_gaussian_dot {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (summable_prod_fin2 _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def thetaTerm2 (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem thetaComponent_eq_tsum {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : thetaComponent κ τ x = ∑' v, thetaTerm2 p κ τ x v := rfl

theorem norm_exp_term (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * (N : ℂ) / (48 * p))‖ =
      Real.exp (-π * (τ.im / (24 * p) * (N : ℝ))) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : 2 * π * Complex.I * τ * (N : ℂ) / (48 * p) =
      (Complex.I * τ) * ((2 * π * N / (48 * p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.norm_exp, h, Complex.re_mul_ofReal, Complex.I_mul_re]
  congr 1
  field_simp
  ring

theorem abs_kernel_le_one {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_thetaTerm_le2 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖thetaTerm2 p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold thetaTerm2
  split_ifs
  · rw [norm_mul, norm_exp_term p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_kernel_le_one hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem summable_norm_thetaTerm {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖thetaTerm2 p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (norm_thetaTerm_le2 hp hκ τ x)
    (summable_gaussian_dot (by positivity))

def thetaExponent2 (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem dot_self_nonneg (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_self_eq_of_kernel_ne_zero {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ)
    {v : Fin 3 → ℤ} (hWitness : κ v ≠ 0) : v ⬝ᵥ v = 48 * (thetaExponent2 n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 hWitness
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := dot_self_nonneg v
    have hc0 : 0 ≤ c := by omega
    unfold thetaExponent2
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem mem_piFinset_of_dot_eq {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def vectorsOfNorm (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem mem_vectorsOfNorm {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ vectorsOfNorm p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold vectorsOfNorm
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_piFinset_of_dot_eq h.1, h⟩⟩

theorem exp_div_qParam_pow {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem indicator_term_eq {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (thetaExponent2 n ⁻¹' {m}).indicator (fun v => thetaTerm2 p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ vectorsOfNorm p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ vectorsOfNorm p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨hDot, hx⟩ := mem_vectorsOfNorm.1 hs
    have hdeg : thetaExponent2 n v = m := by
      unfold thetaExponent2
      rw [hDot]
      omega
    rw [Set.indicator_of_mem (by simpa using hdeg)]
    simp only [thetaTerm2, hx, ↓reduceIte]
    rw [hDot, mul_div_assoc]
    push_cast
    rw [← exp_div_qParam_pow hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases hdeg : thetaExponent2 n v = m
    · rw [Set.indicator_of_mem (by simpa using hdeg)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [thetaTerm2, hx, hk]
        · exact absurd (mem_vectorsOfNorm.2 ⟨by rw [dot_self_eq_of_kernel_ne_zero hn hκ hk, hdeg], hx⟩) hs
      · simp [thetaTerm2, hx]
    · exact Set.indicator_of_notMem (by simpa using hdeg) _

end ThetaQExpansion

open ThetaQExpansion in
theorem theta_qExpansion_exists : ThetaComponentQExpansion := by
  intro p n _ κ _ hn hκ x
  have hnLeNineteen : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ vectorsOfNorm p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖thetaTerm2 p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (summable_norm_thetaTerm hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have hHasPt : HasSum (fun v => thetaTerm2 p κ τ x v / qParam (24 * p) τ ^ n)
        (thetaComponent κ τ x / qParam (24 * p) τ ^ n) := by
      rw [thetaComponent_eq_tsum]
      exact (summable_norm_iff.mp (summable_norm_thetaTerm hp hκ τ.im_pos x)).hasSum.div_const _
    have hFiberSum : ∀ m, ∑' v : ↑(thetaExponent2 n ⁻¹' {m}), thetaTerm2 p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ vectorsOfNorm p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (thetaExponent2 n ⁻¹' {m})
          (fun v => thetaTerm2 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (indicator_term_eq hp hnLeNineteen hκ τ x m),
        tsum_eq_sum (s := vectorsOfNorm p n x m) (fun v hWitness => by simp [hWitness]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have hFiberSum2 : ∀ m, ∑' v : ↑(thetaExponent2 n ⁻¹' {m}), ‖thetaTerm2 p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ vectorsOfNorm p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (thetaExponent2 n ⁻¹' {m})
        (fun v => ‖thetaTerm2 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (indicator_term_eq hp hnLeNineteen hκ τ x m v)]
      rw [tsum_eq_sum (s := vectorsOfNorm p n x m) (fun v hWitness => by simp [hWitness])]
      exact Finset.sum_congr rfl fun v hWitness => by simp [hWitness]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (thetaExponent2 n)).summable
      rw [hFiberSum2 m]
      show ‖((∑ v ∈ vectorsOfNorm p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert hHasPt.tsum_fiberwise (thetaExponent2 n) using 1
      funext m
      rw [hFiberSum m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [mem_vectorsOfNorm]
      simp).symm

end ArithmeticCore.ExtendedVars.RationalPlaces
