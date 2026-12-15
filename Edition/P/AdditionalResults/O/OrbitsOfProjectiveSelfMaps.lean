/- Reading edition
Defines orbits of degree ≥ 2 self-maps with pairwise non-proportional points, shows
shifted orbits are iterates, finds a number field of definition, gives exponential height
growth bounds, and avoids any fixed projective point eventually.
-/

import P.AdditionalResults.T.TransferOfPlaceBoundsToNumberFields
import P.AdditionalResults.P.PullbackSquarefreenessAndJacobianDivisors

namespace E291425
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure WanderingOrbit (f : HomogeneousSelfMap Qbar N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → Qbar
  step : ∀ n, x (n + 1) = f.map_mem2 (x n)
  notProportional : ∀ m n, m ≠ n → ∀ c : Qbar, x m ≠ c • x n

namespace WanderingOrbit
variable {f : HomogeneousSelfMap Qbar N} (o : WanderingOrbit f)

theorem orbit_add_eq_pow (m n : ℕ) : o.x (m + n) = (f.pow n).map_mem2 (o.x m) := by
  rw [HomogeneousSelfMap.pow_eval_eq_iterate]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem exists_number_field_of_orbit_and_coeffs : ∃ K : Subfield Qbar, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := exists_number_field_containing_finset (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem exists_log_height_geometric_bounds (K : Subfield Qbar) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => toSubfieldOrZero K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => toSubfieldOrZero K (o.x n i) := by
  choose F e1 e2 using fun i => exists_homogeneous_lift_of_coeff_mem K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := homogeneous_map_height_estimate (k := Qbar) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.hSolutions y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => toSubfieldOrZero K (o.x n i)) = o.x n := fun n => funext fun i => toSubfield_coe_of_mem (hx n i)
  refine height_growth_of_distinct_orbit (fun n i => toSubfieldOrZero K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.notProportional m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => toSubfieldOrZero K (o.x (n + 1) i)) = fun i => eval (fun j => toSubfieldOrZero K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (toSubfield_coe_of_mem (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem eventually_not_proportional (p : Fin (N + 1) → Qbar) : ∀ᶠ n in atTop, ∀ c : Qbar, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : Qbar), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.notProportional m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.notProportional n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end WanderingOrbit
end E291425
