/- Reading edition
Defines shifts on finite coordinate subsets and derives a profile error of 2e⁻ˣ per
coordinate when bounded shifts depend only on unaffected coordinates.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox ControlData profileToUniformResidues modApproxExistence profileBoundedCoordinateShift commonProfileRenamingCoupling)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace CoordinateShiftProfileEstimates

variable {𝒜 : Type}

def partialShift2 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) (t : Finset 𝒜) : 𝒜 → IntegerObservable :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem partialShift_empty [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) : partialShift2 f Z ∅ = Z := by
  funext α ω
  simp [partialShift2]

theorem partialShift_univ2 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) :
    partialShift2 f Z Finset.univ = map_mem2 (fun v => v + f v) Z := by
  funext α ω
  simp [partialShift2, map_mem2]

theorem partialShift_eq_of_not_mem_support [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hErrorNonneg19 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IntegerObservable) (t : Finset 𝒜) (ω : SampleDomain) {β : 𝒜} (hβ : β ∉ s) : partialShift2 f Z t β ω = Z β ω := by
  simp [partialShift2, hErrorNonneg19 _ β hβ]

theorem partialShift_insert [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hErrorNonneg19 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IntegerObservable) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    partialShift2 f Z (insert a t) = Function.update (partialShift2 f Z t) a
      (fun ω => partialShift2 f Z t a ω + f (fun β => partialShift2 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => partialShift2 f Z t β ω) a = f (fun β => Z β ω) a :=
    hDepends10 a fun β hβ => partialShift_eq_of_not_mem_support hErrorNonneg19 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [partialShift2, ha]
  · simp [partialShift2, h]

theorem dependsOn_compl_singleton {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hErrorNonneg19 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hDepends10 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [hErrorNonneg19 v a ha, hErrorNonneg19 w a ha]

theorem profile_partialShift [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : profileBoundedCoordinateShift) {Z : 𝒜 → IntegerObservable} {z : 𝒜 → ℝ} {x : ℝ}
    (hDataZ : JointLawApproximation Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hErrorNonneg19 : ∀ v, ∀ α ∉ s, f v α = 0)
    (hMeasurable2 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : JointLawApproximation (partialShift2 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [partialShift_empty] using hDataZ
  | insert a t ha ih =>
    have h := hAdd (partialShift2 f Z t) z _ ih a (fun v => f v a)
      (dependsOn_compl_singleton hDepends10 hErrorNonneg19 a) (Real.exp (z a - x)) fun v hvMem => hMeasurable2 v hvMem a
    rw [← partialShift_insert hDepends10 hErrorNonneg19 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem nat_pow_le_exp_of_log_le {p : ℕ} (hp : 0 < p) {logP2 : ℝ} (h : Real.log p ≤ logP2) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * logP2) := by
  have h1 : (p : ℝ) ≤ Real.exp logP2 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_scaled_exp_ratio_le [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CoordinateShiftProfileEstimates

open CoordinateShiftProfileEstimates in
theorem coordinate_shift_profile_estimates : CoordinateShiftProfileReduction := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hRule, hRuleNext, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hExtend8⟩ := ArithmeticCore.E.witt_coordinate_laws
  intro 𝒜 _ _ Z z x hDataZ
  refine ⟨fun {A} {n} S hx => ?_, fun s f hDepends10 hErrorNonneg19 hMeasurable2 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hRule Z z 0 hDataZ (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : ControlData Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.logP2 - x)) := by
      unfold ControlData at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_scaled_exp_ratio_le hx (nat_pow_le_exp_of_log_le hp (S.hP P hP).2 n)
    exact hRuleNext _ Z _ hDataZ.1 hR'
  · obtain ⟨g, hg⟩ := hExtend8 Z _ z 0 _ hDataZ (profile_partialShift hAdd hDataZ hDepends10 hErrorNonneg19 hMeasurable2 Finset.univ)
    refine ⟨g, ?_⟩
    rw [partialShift_univ2] at hg
    unfold IsAdapted at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end ArithmeticCore.NumberFields.SlopeEstimates
