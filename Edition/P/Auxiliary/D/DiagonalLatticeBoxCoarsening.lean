/- Reading edition
Embeds ℤ² into the plane by a rotated scaling, computes the resulting distances, and
averages over shifted box coarsenings of width 2h to find a shift whose weighted step
displacement is at most √2/(2h).
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

namespace Construction10

noncomputable def stageFactor (p : ℤ × ℤ) : EuclideanPlane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem stageFactor_injective : Function.Injective stageFactor := by
  intro p q hpq
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [stageFactor, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem dist_stageFactor_eq (p q : ℤ × ℤ) :
    dist (stageFactor p) (stageFactor q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [stageFactor, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem dist_stageFactor_le_l1 (p q : ℤ × ℤ) :
    dist (stageFactor p) (stageFactor q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [dist_stageFactor_eq, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_stageFactor_le_of_coord_le {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (stageFactor p) (stageFactor q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [dist_stageFactor_eq, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem dist_stageFactor_eq_of_coord_eq {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (stageFactor p) (stageFactor q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_stageFactor_eq, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def boxCoord (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem boxCoord_mono (hh : 0 < h) {t t' : ℤ} (hTLe18 : t ≤ t') : boxCoord h s t ≤ boxCoord h s t' := by
  unfold boxCoord
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem le_boxCoord_of_mul_le (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ boxCoord h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem boxCoord_le_of_le_mul (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : boxCoord h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem sum_abs_boxCoord_sub_shift_eq_one (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |boxCoord h s t - boxCoord h s (t + 2)| = 1 := by
  have e : ∀ s, boxCoord h s (t + 2) = boxCoord h (s + 1) t := fun s => by
    unfold boxCoord; congr 1; push_cast; ring
  have mono : ∀ s, boxCoord h s t ≤ boxCoord h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => boxCoord h s t) h).trans ?_
  show boxCoord h h t - boxCoord h 0 t = 1
  unfold boxCoord
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (boxCoord h s p.1, boxCoord h s p.2)

def ForwardStep (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem ForwardStep.sum_dist_box_le (hh : 0 < h) {p q : ℤ × ℤ} (hpq : ForwardStep p q) :
    ∑ s ∈ range h, dist (stageFactor (box h s p)) (stageFactor (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => dist_stageFactor_le_l1 _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, sum_abs_boxCoord_sub_shift_eq_one hh]

theorem exists_shift_weighted_dist_le (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, ForwardStep (p w) (q w) ∨ ForwardStep (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (stageFactor (box h s (p w))) (stageFactor (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (stageFactor (box h s (p w))) (stageFactor (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.sum_dist_box_le hh
          · simpa only [dist_comm] using h'.sum_dist_box_le hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end Construction10

end TensorWordExpansion

end AuxiliaryTheory
