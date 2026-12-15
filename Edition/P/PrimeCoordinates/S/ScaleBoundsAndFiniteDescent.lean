/- Reading edition
Establishes eventual scale inequalities, compares error and exception rates, proves basic
facts about coordinate lifts, and derives a finite descent principle.
-/

module

public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

structure ScaleBounds3 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem eventually_scale_bounds : ∀ᶠ s : Sc in scaleFilter, ScaleBounds3 s := by
  filter_upwards [eventually_le_log 100, eventually_mul_log_pow_le_lambda 100 2,
      eventually_scale_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
theorem t_pos : 0 < s.t := by linarith [h.t]
theorem hundred_mul_t_le_sq : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem hundred_le_lam : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.hundred_mul_t_le_sq]
theorem one_le_height : 1 ≤ s.lam := by linarith [h.hundred_le_lam]
theorem eventually_lam_pos : 0 < s.lam := by linarith [h.hundred_le_lam]
theorem errorBound_pos (a : ℕ) : 0 < s.invLogPow a := pow_pos (inv_pos.2 h.t_pos) a
theorem exceptionRate_pos (c : ℕ) : 0 < s.invLambdaPow c := pow_pos (inv_pos.2 h.eventually_lam_pos) c
theorem errorBound_antitone {a b : ℕ} (hab : a ≤ b) : s.invLogPow b ≤ s.invLogPow a :=
  pow_le_pow_of_le_one (inv_pos.2 h.t_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem exceptionRate_antitone {a b : ℕ} (hab : a ≤ b) : s.invLambdaPow b ≤ s.invLambdaPow a :=
  pow_le_pow_of_le_one (inv_pos.2 h.eventually_lam_pos).le (inv_le_one_of_one_le₀ h.one_le_height) hab
theorem exceptionRate_le_one (c : ℕ) : s.invLambdaPow c ≤ 1 := h.exceptionRate_antitone (Nat.zero_le c)
theorem lam_mul_exceptionRate_one : s.lam * s.invLambdaPow 1 = 1 := by rw [Sc.invLambdaPow, pow_one,
    mul_inv_cancel₀ h.eventually_lam_pos.ne']
theorem t_pow_mul_errorBound_add (r a : ℕ) : s.t ^ r * s.invLogPow (a + r) = s.invLogPow a := by
  rw [Sc.invLogPow, Sc.invLogPow, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.t_pos.ne', one_pow, mul_one]
theorem hundred_mul_errorBound_succ_le (a : ℕ) : 100 * s.invLogPow (a + 1) ≤ s.invLogPow a := by
  rw [← h.t_pow_mul_errorBound_add 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.errorBound_pos _).le
theorem hundred_mul_errorBound_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.invLogPow b ≤ s.invLogPow a :=
  le_trans (mul_le_mul_of_nonneg_left (h.errorBound_antitone hab) (by norm_num)) (h.hundred_mul_errorBound_succ_le a)
theorem hundred_mul_errorBound_le_one {a : ℕ} (ha : 0 < a) : 100 * s.invLogPow a ≤ 1 := h.hundred_mul_errorBound_le_of_lt ha
theorem twice_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_height hab
theorem hundred_mul_lam_pow_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.hundred_le_lam (pow_pos h.eventually_lam_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.twice_pow_le hab
theorem one_le_lam_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_height
theorem add_lam_pow_le_of_lt {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.hundred_mul_lam_pow_le_of_lt ha, h.hundred_mul_lam_pow_le_of_lt hb, h.one_le_lam_pow m]
theorem hundred_mul_lam_mul_t_sq_le_lam_sq : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lam_pos]
theorem J_le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_height.trans h.J) three_ne_zero
theorem J_le_twice_sq : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le_height]
end ScaleBounds3

theorem eventually_log_pow_add_two_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ k ≤ m,
    400 * Real.log (s.base_proof n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_size_and_log_bounds n h, eventually_le_log (400 * ((m + 1) * ((n + 4) * C₀ + 21))),
      eventually_le_log 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.base_proof n C₀ := by
    have := Real.log_le_self (x := s.base_proof n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSizeBound at this
    linarith
  have hOneLePow : (1 : ℝ) ≤ s.base_proof n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.base_proof n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base_proof n C₀ ^ (m + 1) :=
    calc ((s.base_proof n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base_proof n C₀ * s.base_proof n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.base_proof n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.base_proof n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSizeBound n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSizeBound
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem eventually_one_le_scale_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, 1 ≤ s.base_proof n C₀ := by
  filter_upwards [eventually_size_and_log_bounds n h, eventually_le_log 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSizeBound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem mostPrimes_choice {C₀ : ℕ} {J ε : ℝ} {α : PowerOfTwoConstraints C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : ForMostGoodPrimes ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, ForMostGoodPrimes ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem nondegenerate_coord2 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : Uniform2 (coord2 q l) :=
  (nondegenerate_coord_family hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniform_fibers_equiv (Equiv.funUnique Unit _))
theorem loc_integerLift {q : ℕ} {X : SampleDomain → ZMod q} (h : Loc X) : Loc (lift2 X) := h.comp fun x => (x.val : ℤ)
theorem abs_integerLift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : |(lift2 X ω : ℝ)| ≤ q := by
  rw [lift2, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem nondegenerate_shift_of_indep {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain →
    ℤ} (hX : Uniform2 X) (hi : Indep X V) : Uniform2 (shift2 X V) :=
  (Indep.shearMatrix hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem rename_inv_rename {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem rename_rename_inv {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem exists_digitIndex_ne_pair (q : ℕ) (m : CoordSlot) : ∃ l, m ≠ digitIndex q l :=
  (exists_coord_index_outside q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem exists_of_finite_descent {Y : Type*} {St : ℕ → Y → Prop} {Good : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → Good y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ Good y := by
  by_contra none
  have hDescent : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, hNy⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := hDescent M le_rfl
  linarith [hN y]

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
