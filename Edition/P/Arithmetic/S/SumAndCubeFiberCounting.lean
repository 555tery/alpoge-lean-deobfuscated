/- Reading edition
Counts quadruples of integers in a dyadic range with prescribed sum and sum of cubes, by
changing coordinates to a ternary cubic form and splitting by the gcd with the sum.
-/

module
public import P.Arithmetic.P.PrimitiveTernaryCubicRepresentations

public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting

namespace SumCubeFiberBound

def gcdWithCoordinates (a : ℕ) (y : Fin 3 → ℤ) : ℕ := Int.gcd a (Int.gcd (y 0) (Int.gcd (y 1) (y 2)))

lemma gcd_factor_dvd_all (a : ℕ) (y : Fin 3 → ℤ) :
    (gcdWithCoordinates a y : ℤ) ∣ a ∧ ∀ i, (gcdWithCoordinates a y : ℤ) ∣ y i := by
  have h0 : (gcdWithCoordinates a y : ℤ) ∣ ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ y 0 := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) :=
    Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 1 := Int.gcd_dvd_left ..
  have h4 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 2 := Int.gcd_dvd_right ..
  refine ⟨Int.gcd_dvd_left .., fun i => ?_⟩
  fin_cases i
  · exact h0.trans h1
  · exact h0.trans (h2.trans h3)
  · exact h0.trans (h2.trans h4)

lemma dvd_gcd_factor_of_dvd {a : ℕ} {y : Fin 3 → ℤ} {k : ℤ} (ha : k ∣ a) (hy : ∀ i, k ∣ y i) :
    k ∣ (gcdWithCoordinates a y : ℤ) := by
  unfold gcdWithCoordinates
  exact Int.dvd_coe_gcd ha (Int.dvd_coe_gcd (hy 0) (Int.dvd_coe_gcd (hy 1) (hy 2)))

lemma cubic_form_scale_mul (g a u v w : ℤ) : ternaryCubicForm (g * a) (g * u) (g * v) (g * w) = g ^ 3 * ternaryCubicForm a u v w := by
  unfold ternaryCubicForm; ring

lemma card_le_of_fixed_gcd (K : ℕ → ℕ) (hK : primitiveTernaryCountBound K) (n a g : ℕ) (ha : 1 ≤ a) (hg : g ∣ a)
    (m : ℤ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ ternaryCubicForm a (y 0) (y 1) (y 2) = m ∧ gcdWithCoordinates a y = g) :
    (S.card : ℝ) ≤ K n * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ha
  have hzSpec3 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  set s := a / g with hs
  have has_transfer : (a : ℤ) = g * s := by rw [hs]; exact_mod_cast (Nat.mul_div_cancel' hg).symm
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd ha hg) hg0
  have hinj : Set.InjOn (fun y : Fin 3 → ℤ => fun i => y i / g) S := by
    intro y hy y' hy' h
    funext i
    have e := congrFun h i
    simp only at e
    obtain ⟨_, _, hc⟩ := hS y hy
    obtain ⟨_, _, hc'⟩ := hS y' hy'
    have d := (gcd_factor_dvd_all a y).2 i
    have d' := (gcd_factor_dvd_all a y').2 i
    rw [hc] at d
    rw [hc'] at d'
    rw [← Int.ediv_mul_cancel d, ← Int.ediv_mul_cancel d', e]
  have key := hK n s hs1 (m / (g : ℤ) ^ 3) (S.image fun y i => y i / g) (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hProduct3, hm, hc⟩ := hS y hy
    have hd := (gcd_factor_dvd_all a y).2
    rw [hc] at hd
    have hy' : ∀ i, y i = g * (y i / g) := fun i => (Int.mul_ediv_cancel' (hd i)).symm
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h1 := hProduct3 i
      rw [hy' i, has_transfer, abs_mul, abs_of_pos (by exact_mod_cast hg0 : (0 : ℤ) < g)] at h1
      have : (g : ℤ) * (3 * |y i / g|) ≤ g * s := by linarith
      exact le_of_mul_le_mul_left this (by exact_mod_cast hg0)
    · rw [← hm, has_transfer, hy' 0, hy' 1, hy' 2, cubic_form_scale_mul, Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hzSpec3)]
    · intro p hp ⟨hps, hpy⟩
      have hmul : (g : ℤ) * p ∣ (gcdWithCoordinates a y : ℤ) := by
        refine dvd_gcd_factor_of_dvd ?_ fun i => ?_
        · rw [has_transfer]; exact mul_dvd_mul_left _ hps
        · rw [hy' i]; exact mul_dvd_mul_left _ (hpy i)
      rw [hc] at hmul
      have h1 : (g : ℤ) * p ∣ g * 1 := by simpa using hmul
      have h2 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hzSpec3).mp h1
      have : p ∣ 1 := by exact_mod_cast h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp this))
  rw [Finset.card_image_of_injOn hinj] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self a g) (by positivity)

lemma card_le_divisors_mul_bound (K : ℕ → ℕ) (hK : primitiveTernaryCountBound K) (n a : ℕ) (ha : 1 ≤ a) (m : ℤ)
    (S : Finset (Fin 3 → ℤ)) (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ ternaryCubicForm a (y 0) (y 1) (y 2) = m) :
    (S.card : ℝ) ≤ a.divisors.card * (K n * (a : ℝ) ^ (1 / (n + 1) : ℝ)) := by
  have hmaps : ∀ y ∈ S, gcdWithCoordinates a y ∈ a.divisors := by
    intro y _
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    exact_mod_cast (gcd_factor_dvd_all a y).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_
  refine card_le_of_fixed_gcd K hK n a g ha (Nat.dvd_of_mem_divisors hg) m _ fun y hy => ?_
  obtain ⟨hyS, hyg⟩ := Finset.mem_filter.mp hy
  exact ⟨(hS y hyS).1, (hS y hyS).2, hyg⟩

def pairSumDifferences (x : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3]

lemma restrict_coords_injOn_of_sum_eq (a : ℤ) (T : Finset (Fin 4 → ℤ)) (hT : ∀ x ∈ T, ∑ i, x i = a) : Set.InjOn pairSumDifferences T := by
  intro x hx x' hx' h
  have s := hT x hx
  have s' := hT x' hx'
  simp only [Fin.sum_univ_four] at s s'
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [pairSumDifferences] at e0 e1 e2
  funext i
  fin_cases i <;> simp <;> linarith

lemma rpow_le_eight_mul_rpow (a N : ℕ) (n : ℕ) (haN : a ≤ 8 * N) :
    (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ ((8 : ℝ) * N) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast haN) he
    _ = (8 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (8 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 8 := Real.rpow_one 8

end SumCubeFiberBound

open SumCubeFiberBound in
theorem sum_cube_fiber_bound_holds (hD : ArithmeticCore.IntegralPointCounting2.DivisorCountBound2) (hC :
    FourVariableCubeIdentityAndBounds) :
    SumCubeFiberBound := by
  intro K hK n N hN a b T hT
  have hrhs : (0 : ℝ) ≤ ((8 * divisorBoundConstant n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
    positivity
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using hrhs
  have hIcc : ∀ x ∈ T, ∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N) := fun x hx i =>
    Finset.mem_Icc.mpr ((hT x hx).1 i)
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have ha4 : 4 * (N : ℤ) ≤ a ∧ a ≤ 8 * N := by
    obtain ⟨hb₀, hs₀, -⟩ := hT x₀ hx₀
    rw [← hs₀]
    simp only [Fin.sum_univ_four]
    obtain ⟨relativeMass, u0⟩ := hb₀ 0
    obtain ⟨l1, u1⟩ := hb₀ 1
    obtain ⟨routing_lower_bound, hLeMul3⟩ := hb₀ 2
    obtain ⟨routing_index_count_le_two_pow_T, hLeU⟩ := hb₀ 3
    constructor <;> linarith
  lift a to ℕ using (by linarith)
  have hA7 : 1 ≤ a := by
    have : (1 : ℤ) ≤ a := by linarith
    exact_mod_cast this
  have haN : a ≤ 8 * N := by exact_mod_cast ha4.2
  have hS : ∀ y ∈ T.image pairSumDifferences, (∀ i, 3 * |y i| ≤ (a : ℤ)) ∧
      ternaryCubicForm a (y 0) (y 1) (y 2) = ternaryCubicForm a (pairSumDifferences x₀ 0) (pairSumDifferences x₀ 1)
          (pairSumDifferences x₀ 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1, h2, h3⟩ := hC N x (hIcc x hx)
    obtain ⟨-, -, -, hXZeroBound⟩ := hC N x₀ (hIcc x₀ hx₀)
    simp only [(hT x hx).2.1, (hT x hx).2.2] at h0 h1 h2 h3
    simp only [(hT x₀ hx₀).2.1, (hT x₀ hx₀).2.2] at hXZeroBound
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [pairSumDifferences] using h0
      · simpa [pairSumDifferences] using h1
      · simpa [pairSumDifferences] using h2
    · have e : 3 * ternaryCubicForm a (pairSumDifferences x 0) (pairSumDifferences x 1) (pairSumDifferences x 2) =
          3 * ternaryCubicForm a (pairSumDifferences x₀ 0) (pairSumDifferences x₀ 1) (pairSumDifferences x₀ 2) := by
        simp only [ternaryCubicForm, pairSumDifferences, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination h3 - hXZeroBound
      exact mul_left_cancel₀ three_ne_zero e
  have hcard := card_le_divisors_mul_bound K hK (2 * n + 1) a hA7 _ (T.image pairSumDifferences) hS
  rw [Finset.card_image_of_injOn (restrict_coords_injOn_of_sum_eq a T fun x hx => (hT x hx).2.1)] at hcard
  have he : (1 / (((2 * n + 1 : ℕ) : ℝ) + 1) : ℝ) = 1 / (2 * n + 2) := by push_cast; ring
  rw [he] at hcard
  have haPos : (0 : ℝ) < a := Nat.cast_pos.mpr hA7
  have hPowBound8 : (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) =
      (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
    rw [← Real.rpow_add haPos]
    congr 1
    field_simp
    ring
  calc (T.card : ℝ) ≤ a.divisors.card * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) := hcard
    _ ≤ (divisorBoundConstant n * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hD n a hA7) (by positivity)
    _ = divisorBoundConstant n * K (2 * n + 1) * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by rw [← hPowBound8]; ring
    _ ≤ divisorBoundConstant n * K (2 * n + 1) * (8 * (N : ℝ) ^ (1 / (n + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_le_eight_mul_rpow a N n haN) (by positivity)
    _ = ((8 * divisorBoundConstant n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by push_cast; ring

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
