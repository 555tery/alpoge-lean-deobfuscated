/- Reading edition
Relates logarithmic houses to infinite places and norms, constructs common denominator
ideals, and obtains integral linear combinations with controlled norm factors.
-/

import P.ExplicitBounds.L.LogHouseAndIdealBounds

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.SectionConstruction
open NumberField Module StatementData Height

variable {F : Type} [Field F] [NumberField F]

theorem infinite_place_le_exp_log_house2 (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (HeightElimination.logHouse x) :=
  (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_le_iff_forall_infinite_place_le x
      (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 x)).mp le_rfl v

theorem log_house_nonneg (x : 𝓞 F) : 0 ≤ HeightElimination.logHouse x :=
  ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 x

theorem log_house_le_of_forall_infinite_place_le (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : HeightElimination.logHouse x ≤ L :=
  (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_le_iff_forall_infinite_place_le x hL).mpr h

theorem integer_log_height_norm_eq_sum_log {x : 𝓞 F} (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_norm_eq_sum_log x hx

theorem integer_log_height_norm_le_finrank_mul_house (x : 𝓞 F) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * HeightElimination.logHouse x :=
  ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_norm_le_finrank_mul_house x

theorem logHouse_intCast (n : ℤ) : HeightElimination.logHouse (n : 𝓞 F) = ArithmeticCore.integerLogHeight n :=
  ArithBounds.NumberFieldReduction2.logHouse_intCast n

omit [NumberField F] in
theorem exp_bounds_of_log_approx {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)

theorem log_abs_norm_span_eq_integer_log_height_norm {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold ArithmeticCore.integerLogHeight
  rw [hc, max_eq_right h1]

theorem exists_denominator_ideal_with_norm_bound (hCD :
    ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedDenominatorClearingStatement) {ζ : Type}
    [Fintype ζ] (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧
      Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I =
          Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, hDProp, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with hDEq5
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [hDEq5]
  have hDNeZero : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have hDoNeZero : Do ≠ 0 := fun h => hDNeZero (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with hMem32
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have hNormNeZero : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have hINormNeZero : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hNormLe : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hNormNeZero)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have hLogHeightD : ArithmeticCore.integerLogHeight (D : ℤ) = Real.log D := by
      unfold ArithmeticCore.integerLogHeight
      rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hINormNeZero) (by exact_mod_cast hNormLe)
    rw [log_abs_norm_span_eq_integer_log_height_norm                   hDoNeZero] at h1
    have h2 := integer_log_height_norm_le_finrank_mul_house Do
    rw [hDEq5, logHouse_intCast, hLogHeightD] at h2
    have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left hDProp hFinrankNonneg
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro n hn
    have hmem : ∀ i, Do ∣ n * y i := fun i => by
      have : n * y i ∈ Ideal.span {Do} := by
        rw [hI, mul_comm]; exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨some i, rfl⟩)
      exact Ideal.mem_span_singleton.mp this
    choose e he using hmem
    let m : Option ζ → 𝓞 F := fun o => Option.elim o n e
    refine ⟨m, rfl, fun i => ?_, ?_⟩
    · have h1 : (n : F) * (y i : F) = (Do : F) * (e i : F) := by exact_mod_cast he i
      rw [(hy i).1, hDF] at h1
      apply mul_left_cancel₀ hDNeZero
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have hSpanMul : Ideal.span {Do} * Ideal.span (Set.range m) =
          Ideal.span {n} * Ideal.span (Set.range c) := by
        have hc : ∀ o, Do * m o = n * c o := fun o => by
          cases o with
          | none => exact mul_comm _ _
          | some i => exact (he i).symm
        rw [Ideal.span_mul_span, Ideal.span_mul_span]
        congr 1
        ext r
        simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨n, rfl, c j, ⟨j, rfl⟩, (hc j).symm⟩
        · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨Do, rfl, m j, ⟨j, rfl⟩, hc j⟩
      have h2 := congrArg Ideal.absNorm hSpanMul
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← hMem32] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hNormNeZero) h3

theorem exists_coprime_ideal {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ upperUnit : Ideal (𝓞 F), upperUnit ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
          Ideal.absNorm upperUnit
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ upperUnit, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm upperUnit = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨upperUnit, hFactor⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨upperUnit, fun h => hs0 (by rw [hFactor, h, Ideal.mul_bot]), by rw [hFactor, map_mul],
    fun U hU hUNeZero => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have hSpanNeBot : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hmmNeBot : mm ≠ ⊥ := fun h => hSpanNeBot (by rw [hmm, h, Ideal.mul_bot])
  have hNormMem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, hFactor]; ring
    rw [this]; exact Ideal.mul_mem_mul hNormMem (Ideal.mem_span_singleton_self L₀)
  obtain ⟨traceCenter, hzMem, hMemEq⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp hzMem
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← hMemEq, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.SectionConstruction
