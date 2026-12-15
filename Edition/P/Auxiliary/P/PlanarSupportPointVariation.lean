/- Reading edition
Constructs a closed sequence of planar support points approximating every directional
support value while bounding projected variation by twice the corresponding width.
-/

module

public import P.Auxiliary.D.DirectionalProjectionIntegrals

@[expose] public section

open Finset Real
noncomputable section
namespace AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
open PlanarValuation PlanarValuation.PlanarSupport
variable {V : Type} [Fintype V] [Nonempty V]

private theorem abs_sub_le_variation_sub (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem two_mul_abs_sub_le_closed_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := abs_sub_le_variation_sub g (Nat.zero_le i)
  have h2 := abs_sub_le_variation_sub g hij
  have h3 := abs_sub_le_variation_sub g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def IsSupportPoint (y : V → EuclideanPlane) (θ : ℝ) (p : EuclideanPlane) : Prop := p ∈ Set.range y ∧
    ∀ v, directionalProjection θ (y v) ≤ directionalProjection θ p

omit [Fintype V] [Nonempty V] in
theorem IsSupportPoint.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q : EuclideanPlane} (hp : IsSupportPoint y θ p)
    (hq : IsSupportPoint y θ' q) :
    directionalProjection θ q ≤ directionalProjection θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem IsSupportPoint.support_eq_projection {y : V → EuclideanPlane} {θ : ℝ} {p : EuclideanPlane} (hp :
    IsSupportPoint y θ p) : supportFunction (Set.range y) θ = directionalProjection θ p :=
  le_antisymm (range_support_le hp.2) (projection_le_support (bounded_finite_range y) hp.1 θ)

theorem exists_periodic_path (y : V → EuclideanPlane) : ∃ P : ℝ → EuclideanPlane, (∀ θ, IsSupportPoint y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick hPickMax using fun g : EuclideanPlane → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (directionalProjection θ)), fun θ => ⟨⟨_, rfl⟩, hPickMax _⟩, ?_⟩
  have : directionalProjection (2 * π) = directionalProjection 0 := by
    funext p
    simp [directionalProjection]
  simp only [this]

private theorem sin_mul_projection_identity (φ a b : ℝ) (e : EuclideanPlane) :
    sin (b - a) * directionalProjection φ e = sin (b - φ) * directionalProjection a e - sin (a - φ) * directionalProjection b e := by
  simp only [directionalProjection, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem IsSupportPoint.lower_left_trace_eq_zero {y : V → EuclideanPlane} {φ a b : ℝ} {p q : EuclideanPlane} (hp :
    IsSupportPoint y a p) (hq : IsSupportPoint y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : directionalProjection φ q ≤ directionalProjection φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : directionalProjection a (q - p) ≤ 0 := by rw [directional_projection_sub]; linarith [hp.le hq]
  have h4 : 0 ≤ directionalProjection b (q - p) := by rw [directional_projection_sub]; linarith [hq.le hp]
  have h5 : sin (b - a) * directionalProjection φ (q - p) ≤ 0 := by
    rw [sin_mul_projection_identity]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have hFactorNonpos := nonpos_of_mul_nonpos_right h5 hpos
  rw [directional_projection_sub] at hFactorNonpos
  linarith

private def variationPotential (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem abs_projection_sub_le_potential_sub {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ,
    IsSupportPoint y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |directionalProjection φ (P b) - directionalProjection φ (P a)| ≤
      variationPotential (fun θ => directionalProjection φ (P θ)) φ (supportFunction (Set.range y) φ)
          (supportFunction (Set.range y) (φ + π)) b -
      variationPotential (fun θ => directionalProjection φ (P θ)) φ (supportFunction (Set.range y) φ)
          (supportFunction (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, directionalProjection φ (P θ) ≤ supportFunction (Set.range y) φ := fun θ =>
      projection_le_support (bounded_finite_range y) (hP θ).1 φ
  have hm : ∀ θ, -directionalProjection φ (P θ) ≤ supportFunction (Set.range y) (φ + π) := fun θ =>
    directional_projection_add_pi φ (P θ) ▸ projection_le_support (bounded_finite_range y) (hP θ).1 (φ + π)
  have hProjectionLeOfBLe : b ≤ φ → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h => by
    have := (hP a).lower_left_trace_eq_zero (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => directional_projection_add_pi (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → directionalProjection φ (P b) ≤ directionalProjection φ (P a) := fun h h' =>
      (hP a).lower_left_trace_eq_zero (hP b) h.le hab h'
  have hProjectionLeOfPiLt : φ + π < a → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h => by
    have := (hP a).lower_left_trace_eq_zero (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [directional_projection_add_pi, directional_projection_add_pi] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [variationPotential]
  by_cases h1 : b ≤ φ
  · have := hProjectionLeOfBLe h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := hProjectionLeOfPiLt (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem projection_variation_le_twice_width {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ,
    IsSupportPoint y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))| ≤
      2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (supportFunction (Set.range y) φ + supportFunction (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [directional_projection_add_pi, abs_neg]
    rw [add_assoc φ, ← two_mul π, support_periodic, add_comm (supportFunction _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := variationPotential (fun θ => directionalProjection ψ (P θ)) ψ (supportFunction (Set.range y) ψ)
      (supportFunction (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |directionalProjection ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [directional_projection_sub]
        exact abs_projection_sub_le_potential_sub hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, variationPotential]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem exists_grid_angle_near {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem exists_closed_support_approximation (y : V → EuclideanPlane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ →
    EuclideanPlane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |directionalProjection φ (p (i + 1) - p i)| ≤ 2 * (supportFunction (Set.range y) φ +
        supportFunction (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, supportFunction (Set.range y) θ ≤ directionalProjection θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := exists_periodic_path y
  obtain ⟨R, hRPos, hR⟩ := (bounded_finite_range y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hMeshMulEq : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have hMeshErrorLeEta : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [hMeshMulEq, hP0], ?_, fun θ => ?_⟩
  · exact projection_variation_le_twice_width hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) hMeshMulEq
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have hProjectionPeriod : ∀ q, directionalProjection θ q = directionalProjection (θ - k • (2 * π)) q := fun q => by
    simp only [directionalProjection, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := exists_grid_angle_near (Nat.cast_pos.1 hn') hk
  have hProjectionDistBound : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, range_support_le fun v => ?_⟩
  have h1 := projection_le_add_angle_error (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := projection_le_add_angle_error (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [hProjectionPeriod, hProjectionPeriod]
  linarith [(hP (i * (2 * π / n))).2 v, hProjectionDistBound _ ⟨v, rfl⟩, hProjectionDistBound _ (hP (i * (2 * π / n))).1]

end AuxiliaryTheory.FourPointObstruction.PlanarSupportGeometry
