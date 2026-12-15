/- Reading edition
Extends the natural abc inequality to coprime signed integer triples and removes the
coprimality restriction by dividing through by the gcd.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

open StatementData

private lemma abc_bound_coprime_integers {ε K : ℝ} (h : AbcInequalityAt ε K) {x y z : ℤ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hxyz : x + y = z) (hcop : Int.gcd x y = 1) :
    ((max (max |x| |y|) |z| : ℤ) : ℝ) ≤ K * (abcRadical (x * y * z).natAbs : ℝ) ^ (1 + ε) := by
  have hu : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hyAbsPos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hw : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have huv : Nat.Coprime x.natAbs y.natAbs := hcop
  have hsum : x.natAbs + y.natAbs = z.natAbs ∨ y.natAbs + z.natAbs = x.natAbs ∨
      x.natAbs + z.natAbs = y.natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul, ← Int.natCast_natAbs x, ← Int.natCast_natAbs y,
    ← Int.natCast_natAbs z]
  generalize x.natAbs = u at *
  generalize y.natAbs = v at *
  generalize z.natAbs = w at *
  rcases hsum with rfl | rfl | rfl
  · have hm : max (max (u : ℤ) v) ((u + v : ℕ) : ℤ) = ((u + v : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast]
    exact h u v (u + v) hu hyAbsPos huv rfl
  · have hm : max (max ((v + w : ℕ) : ℤ) v) (w : ℤ) = ((v + w : ℕ) : ℤ) := by omega
    rw [hm, Int.cast_natCast, show (v + w) * v * w = v * w * (v + w) by ring]
    exact h v w (v + w) hyAbsPos hw (by simpa using huv.symm) rfl
  · have hm : max (max (u : ℤ) ((u + w : ℕ) : ℤ)) (w : ℤ) = ((u + w : ℕ) : ℤ) := by
      omega
    rw [hm, Int.cast_natCast, show u * (u + w) * w = u * w * (u + w) by ring]
    exact h u w (u + w) hu hw (by simpa using huv) rfl

theorem abc_bound_implies_gcd_scaled_bound : AbcBoundImpliesGcdScaledBound := by
  intro ε K h a b c ha hb hc habc
  have hGcdPos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hcop := Int.gcd_div_gcd_div_gcd hGcdPos
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  generalize Int.gcd a b = g at *
  obtain ⟨a', rfl⟩ := hga
  obtain ⟨b', rfl⟩ := hgb
  subst habc
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hGcdPos.ne'
  rw [← mul_add] at hc ⊢
  simp only [Int.mul_ediv_cancel_left _ hg0] at hcop ⊢
  have key := abc_bound_coprime_integers h (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb)
    (right_ne_zero_of_mul hc) rfl hcop
  have hm : max (max |(g : ℤ) * a'| |(g : ℤ) * b'|) |(g : ℤ) * (a' + b')| =
      (g : ℤ) * max (max |a'| |b'|) |a' + b'| := by
    simp only [abs_mul, Nat.abs_cast, mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℤ) g)]
  rw [hm, Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg g) |>.trans_eq (by ring)

end ArithmeticResults
