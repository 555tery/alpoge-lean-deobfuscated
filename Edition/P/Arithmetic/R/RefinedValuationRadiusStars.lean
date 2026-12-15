/- Reading edition
Constructs a centered star from refined directional valuations, proving preservation of
the real coordinate, finite support and zero sum of orders, and approximation by
constants.
-/

import P.Arithmetic.R.RefinedRankTwoValuationConstruction

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : AdmissibleTransformation l D z c) {a ρ : PadicAlgCl p} (h : AdmissibleRadius c a ρ) (o : Bool)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem refined_dim_eq_base_dim (g : F) : size2 (directionalValuation H h o g) = size2 (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (refinedValuation_spec H h o hg).2.1

theorem refined_order_eq_of_slope {g : F} (hg : g ≠ 0) {n : ℤ} (hn : HasDirectionalOrder H a ρ o g n) :
    secondaryOrder (directionalValuation H h o g) = n :=
  (refinedValuation_spec H h o hg).2.2.2 n hn

theorem refined_order_const (t : K) : secondaryOrder (directionalValuation H h o (ι t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact dim_order_zero.2
  · exact refined_order_eq_of_slope H h o ((map_ne_zero _).2 ht) (rowSlope_const H o t)

theorem refined_lt_one_of_base_lt_one {x : F} (hx : H.v a ρ x < 1) : directionalValuation H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), adapted_lt_iff_dim_lt H h0 one_ne_zero, map_one, dim_order_one.1] at hx
  rw [← not_le, le_iff_dim_order one_ne_zero (valuation_ne_zero2 _ h0), refined_dim_eq_base_dim, dim_order_one.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem valuation_order_zpow2 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : secondaryOrder (w (s ^ n)) =
    n * secondaryOrder (w s) := by
  induction n using Int.induction_on with
  | zero => simp [dim_order_one.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (dim_order_mul (valuation_ne_zero2 _ (zpow_ne_zero _ hs)) (valuation_ne_zero2 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (dim_order_mul (valuation_ne_zero2 _ (zpow_ne_zero _ hs))
        (valuation_ne_zero2 _ (inv_ne_zero hs))).2, ih,
      (dim_order_inv w hs).2]; ring

theorem exists_const_residue_of_refined_le_one (g : F) (hg : directionalValuation H h o g ≤ 1) : ∃ t : K,
    directionalValuation H h o (g - ι t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have hStepAux5 : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := coordinate_sub_constant_ne_zero H h a
  have outSlot : secondaryOrder (directionalValuation H h o (z - ι a)) ≠ 0 := by
    rw [refined_order_eq_of_slope H h o s0 (rowSlope_linear H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := multiplicative_induction_of_ray_units H h (fun g => ∃ (t : K) (n : ℤ) (x : F), t ≠ 0 ∧
      directionalValuation H h o (x - 1) < 1 ∧
      g = ι t * (z - ι a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, refined_lt_one_of_base_lt_one H h o (hx a ρ h), by simp⟩) ?_ ?_ g hStepAux5
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : ι t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : directionalValuation H h o (ι t) * directionalValuation H h o ((z - ι a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, valuation_eq_one_of_sub_one_lt _ hx, mul_one]
    have e2 := (dim_order_mul (valuation_ne_zero2 (directionalValuation H h o) t0) (valuation_ne_zero2
        (directionalValuation H h o) (zpow_ne_zero n s0))).2
    rw [e1, dim_order_one.2, refined_order_const, valuation_order_zpow2 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right outSlot
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (directionalValuation H h o (ι (a - α))) (directionalValuation H h o (z - ι a)) with t | t | t
    · refine ⟨1, 1, 1 + ι (a - α) / (z - ι a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero2 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ refined_order_const H h o _) outSlot
    · have t0 : ι (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero' t
      refine ⟨a - α, 0, 1 + (z - ι a) / ι (a - α), (map_ne_zero ι).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero2 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, valuation_eq_one_of_sub_one_lt _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := valuation_eq_one_of_sub_one_lt _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem exists_const_with_same_base_value (g : F) : ∃ t : K, H.v a ρ g = H.v a ρ (ι t) := by
  by_cases hStepAux5 : g = 0
  · exact ⟨0, by simp [hStepAux5]⟩
  refine multiplicative_induction_of_ray_units H h (fun g => ∃ t : K, H.v a ρ g = H.v a ρ (ι t)) (fun t _ =>
      ⟨t, rfl⟩) (fun α => ⟨_, valuation_z_sub_const H h α⟩)
    (fun x hx => ⟨1, by rw [valuation_eq_one_of_sub_one_lt _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g hStepAux5
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (InOpenDiscOrAnnulus c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev DiscDirection2 : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def DiscDirection2.directionCenter (d : DiscDirection2 a ρ pick) : K := Option.elim d a (·.1)

include h h1 in
theorem DiscDirection2.admissible_center_and_dist_le_radius (d : DiscDirection2 a ρ pick) : AdmissibleRadius c
    (DiscDirection2.directionCenter pick d) ρ ∧ ‖a - DiscDirection2.directionCenter pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [DiscDirection2.directionCenter]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def DiscDirection2.directionOfPoint (b : K) : DiscDirection2 a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (norm_sub_le_max_norm_sub _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def DiscDirection2.directionValuation (d : DiscDirection2 a ρ pick) : Valuation F Γ :=
    directionalValuation H (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1 (Option.isNone d)

include h2 in
theorem DiscDirection2.finite_order_support_and_finsum_eq_zero (g : F) (hg : g ≠ 0) : (Function.support fun d =>
    secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g)).Finite ∧
    ∑ᶠ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g) = 0) →
      (Function.support fun d => secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g)).Finite ∧
          ∑ᶠ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine multiplicative_induction_of_ray_units H h (fun g => (Function.support fun d =>
      secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g)).Finite ∧
    ∑ᶠ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d g) = 0) (fun t _ => zero _ fun d =>
        refined_order_const H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg secondaryOrder (valuation_eq_one_of_sub_one_lt
        (DiscDirection2.directionValuation H h pick h1 d)
      (refined_lt_one_of_base_lt_one H (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1 _
          (hx _ _ (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1)))).trans
          dim_order_one.2) ?_ ?_ g hg
  · have e : ∀ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d (z - ι α)) = if Option.isNone d then
        (if ‖α - DiscDirection2.directionCenter pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α -
            DiscDirection2.directionCenter pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      refined_order_eq_of_slope H (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1 _
          (coordinate_sub_constant_ne_zero H h α) (rowSlope_linear H (DiscDirection2.admissible_center_and_dist_le_radius
          h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => secondaryOrder (DiscDirection2.directionValuation H h pick h1 d (z - ι α))) ⊆
          ({none, DiscDirection2.directionOfPoint pick h1 h2 α} : Finset (DiscDirection2 a ρ pick)) := by
        rintro (_ | ⟨b, hb, hIdentity5⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (if_neg hn))
          simp [DiscDirection2.directionOfPoint, hα, h2 _ _ this, hIdentity5]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [DiscDirection2.directionOfPoint, hα]), e, e]
      simp [DiscDirection2.directionOfPoint, DiscDirection2.directionCenter, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, hIdentity5⟩)
      · simp [e, DiscDirection2.directionCenter, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((norm_sub_le_max_norm_sub α b a).trans (max_le hn.le hb))
        simp [e, DiscDirection2.directionCenter, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => secondaryOrder (DiscDirection2.directionValuation H h pick h1 d (x * y))) =
        fun d => secondaryOrder (DiscDirection2.directionValuation H h pick h1 d x) + secondaryOrder
            (DiscDirection2.directionValuation H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (dim_order_mul (valuation_ne_zero2 _ hx) (valuation_ne_zero2 _ hy)).2]
    beta_reduce
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => secondaryOrder (DiscDirection2.directionValuation H h pick h1 d x⁻¹)) = fun d =>
        -secondaryOrder (DiscDirection2.directionValuation H h pick h1 d x) :=
      funext fun d => (dim_order_inv _ hx).2
    beta_reduce
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem DiscDirection2.size (d : DiscDirection2 a ρ pick) (g : F) : size2 (DiscDirection2.directionValuation H h pick h1 d g) =
    size2 (H.v a ρ g) := by
  rw [H.target_matches a ρ _ ρ h (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1 rfl
      (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).2]
  exact refined_dim_eq_base_dim H _ _ g

include h2 in
theorem DiscDirection2.exists_constant_of_all_directions_le_one (g : F) (hg : ∀ d,
    DiscDirection2.directionValuation H h pick h1 d g ≤ 1) : ∃ t : K, H.v a ρ (g - ι t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : K, DiscDirection2.directionValuation H h pick h1 none (g - ι t) < 1 :=
      exists_const_residue_of_refined_le_one H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have hStepAux5 : g - ι t ≠ 0 := fun e => by simp [e] at hn
  have directionCenter : ∀ d, DiscDirection2.directionValuation H h pick h1 d (ι t) ≤ 1 := fun d => by
    have e : ι t = g - (g - ι t) := by ring
    have h0 : DiscDirection2.directionValuation H h pick h1 none (ι t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : ι t = 0
    · simp [t0]
    have o : ∀ d, secondaryOrder (DiscDirection2.directionValuation H h pick h1 d (ι t)) = 0 := fun d => refined_order_const H _ _ t
    rw [le_iff_dim_order (valuation_ne_zero2 _ t0) one_ne_zero, DiscDirection2.size, o] at h0 ⊢
    exact h0
  rw [le_iff_dim_order one_ne_zero (valuation_ne_zero2 _ hStepAux5), dim_order_one.1] at hn
  rw [← not_le, le_iff_dim_order one_ne_zero (valuation_ne_zero2 _ hStepAux5), dim_order_one.1, dim_order_one.2,
      DiscDirection2.size, not_or, not_and, not_le] at ht
  have relativeMass := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := DiscDirection2.finite_order_support_and_finsum_eq_zero H h pick h1 h2 _ hStepAux5
  have := single_le_finsum none f fun d => (le_one_iff_order_nonneg3 (valuation_ne_zero2 _ hStepAux5)
      ((DiscDirection2.size H h pick h1 d _).trans relativeMass.symm)).1
    (Valuation.map_sub_le _ (hg d) (directionCenter d))
  exact absurd (ht.2 relativeMass) (not_lt.2 (s ▸ this))

def DiscDirection2.star : DirectionalValuationSystem p K F D where
  Dir := DiscDirection2 a ρ pick
  projectedUnitValuation := H.v a ρ
  w := DiscDirection2.directionValuation H h pick h1
  δ0 := H.δ a
  δ d := H.δ (DiscDirection2.directionCenter pick d)
  small := by
    have := adapted_algebraMap_strictMono H.toHypotheses2 a ρ (s := (p : K)) (t := 1) (by
      rw [norm_p_eq_inv, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  real2 := H.real a ρ
  size := DiscDirection2.size H h pick h1
  const d t := refined_order_const H _ _ t
  scale := exists_const_with_same_base_value H h
  value d g hg := exists_const_residue_of_refined_le_one H _ _ g hg
  fin g := by
    by_cases hStepAux5 : g = 0
    · simp [hStepAux5, dim_order_zero.2]
    · exact (DiscDirection2.finite_order_support_and_finsum_eq_zero H h pick h1 h2 g hStepAux5).1
  sum g := by
    by_cases hStepAux5 : g = 0
    · simp [hStepAux5, dim_order_zero.2]
    · exact (DiscDirection2.finite_order_support_and_finsum_eq_zero H h pick h1 h2 g hStepAux5).2
  regular := DiscDirection2.exists_constant_of_all_directions_le_one H h pick h1 h2
  alpha_grade_zero_projection := H.ap a ρ h
  ap d := refined_pathApprox H _ _
  compat d := H.compat a _ ρ h (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).1
      (DiscDirection2.admissible_center_and_dist_le_radius h pick h1 d).2
end Star

theorem nonempty_centered_radius_star {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : AdmissibleRadius (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (InOpenDiscOrAnnulus (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (CenteredRadiusStar A j a ρ pick) := by
  refine ⟨{
    S := DiscDirection2.star (A.H j) h pick h1 h2
    center2 := DiscDirection2.directionCenter pick
    top := none
    directionOfPoint := DiscDirection2.directionOfPoint pick h1 h2
    projectedUnitValuation := rfl
    side := fun d => ⟨?_, rfl⟩
    centeredTop := rfl
    downSpec := fun b hb => by rw [DiscDirection2.directionOfPoint, dif_pos hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : IsDirectionalGermValuation A j (DiscDirection2.directionCenter pick d) ρ (Option.isNone d)
      (DiscDirection2.directionValuation (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := refinedValuation_spec (A.H j) (DiscDirection2.admissible_center_and_dist_le_radius
          h pick h1 d).1 (Option.isNone d) hg
      rw [HasDirectionalOrder, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = DiscDirection2.directionOfPoint pick h1 h2 b
      rw [DiscDirection2.directionOfPoint, dif_pos hb]
      exact congrArg some (Subtype.ext e.symm)

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
