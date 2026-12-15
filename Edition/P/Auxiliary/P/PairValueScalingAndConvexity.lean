/- Reading edition
Records how pair values transform under scaling and constant shifts, proves positive
homogeneity under a homogeneity hypothesis, and establishes convexity of the value in the
scale and weight parameters.
-/

module

public import P.Auxiliary.P.PairingProductsAndRowComparison

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale (e : Compatibility A) (a b : ℝ) : (e.scale_transfer_props a).scale_transfer_props b =
    e.scale_transfer_props (b * a) := by
  simp only [Compatibility.scale_transfer_props, smul_smul, mul_assoc]

omit [Fintype A] in
theorem up_zero (e : Compatibility A) : e.up 0 = e := by
  simp only [Compatibility.up, add_zero]

omit [Fintype A] in
theorem scale_up_eq_up_scale (e : Compatibility A) (c t : ℝ) : (e.up c).scale_transfer_props t =
    (e.scale_transfer_props t).up (t * c) := by
  simp only [Compatibility.up, Compatibility.scale_transfer_props, mul_add]
  rfl

theorem scale_base_eq_base (t : ℝ) : (Compatibility.basis2 A).scale_transfer_props t = Compatibility.basis2 A := by
  simp only [Compatibility.basis2, Compatibility.scale_transfer_props, smul_zero, mul_zero]

theorem basis_radius : (Compatibility.basis2 A).radius2 = 0 := by
  simp [Compatibility.basis2, Compatibility.radius2]

theorem stack_up_eq_up_sum {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, Compatibility (B p)) (c : P → ℝ) :
    (Compatibility.stack fun p => (e p).up (c p)) = (Compatibility.stack e).up (∑ p, c p) := by
  simp only [Compatibility.stack, Compatibility.up, sum_add_distrib]
  rfl

theorem exists_identity_tensor_ne_zero [Nonempty A] : ∃ ω, (Compatibility.basis2 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (Compatibility.basis2 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [Compatibility.basis2] at h1

theorem pair_base_T_ne_zero (s : ℝ) {u : Compatibility A} (hu : ∃ ω, u.T ω ≠ 0) : (pair2 s (Compatibility.basis2 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (pair2 s (Compatibility.basis2 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [pair2, contract2, WeightedTensor.up, Compatibility.basis2, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem pair_scale_eq_scale_pair (s t : ℝ) (τ u : Compatibility A) : pair2 (t * s) (τ.scale_transfer_props t)
    (u.scale_transfer_props t) = (pair2 s τ u).scale_transfer_props t := by
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensor.scale_transfer_props, WeightedTensor.withGeometry,
      Compatibility.scale_transfer_props]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem pair_scale_value_eq_mul (hF : F.PositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : Compatibility A) :
    (pair2 (t * s) (τ.scale_transfer_props t) (u.scale_transfer_props t)).eval3 F = t * (pair2 s τ u).eval3 F := by
  rw [pair_scale_eq_scale_pair, WeightedTensor.value_scale F hF _ ht]

theorem pair_up_value_eq_add (s c : ℝ) (τ u : Compatibility A) : (pair2 s (τ.up c) u).eval3 F = (pair2 s τ u).eval3 F + c := by
  rw [← WeightedTensor.value_up]
  congr 1
  simp only [pair2, contract2, WeightedTensor.up, Compatibility.up]
  congr 1
  ring

theorem self_value_scale_eq_mul (hF : F.PositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : Compatibility A) :
    (τ.scale_transfer_props t).auxiliary_structure_of_components F = t * τ.auxiliary_structure_of_components F := by
  have h := pair_scale_value_eq_mul F hF 0 ht τ (Compatibility.basis2 A)
  rwa [mul_zero, scale_base_eq_base] at h

theorem self_value_up_eq_add (c : ℝ) (τ : Compatibility A) : (τ.up c).auxiliary_structure_of_components F =
    τ.auxiliary_structure_of_components F + c := pair_up_value_eq_add F 0 c τ _

theorem ex_eq_exp_value {a : WeightedTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.eval3 F / G) := by simp [WeightedTensor.ex, h]

theorem pair_base_base_value_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (pair2 s (Compatibility.basis2 A)
    (Compatibility.basis2 A)).eval3 F = 0 := by
  have h := ex_identity_pair_eq_one (A := A) F hs 1
  rwa [ex_eq_exp_value F (pair_base_T_ne_zero s exists_identity_tensor_ne_zero), div_one, Real.exp_eq_one_iff] at h

theorem pair_value_le_base_add_self (s : ℝ) {τ u : Compatibility A} (h : (pair2 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (pair2 0 τ (Compatibility.basis2 A)).T ≠ 0) :
    (pair2 s τ u).eval3 F ≤ (pair2 s (Compatibility.basis2 A) u).eval3 F + τ.auxiliary_structure_of_components F := by
  have cut := WeightedTensor.Reaches.value_le F (pair_reaches_product_zero_shift s τ u) h
  rwa [WeightedTensor.value_mul F (pair_base_T_ne_zero s hu) (by exact hτ), WeightedTensor.value_shift F _ hτ] at cut

theorem eval_with_geometry_convex (a : WeightedTensor) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v,
    a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.withGeometry ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).eval3 F ≤
      (1 - θ) * (a.withGeometry y w c).eval3 F + θ * (a.withGeometry y' w' c').eval3 F := by
  have key := WeightedTensor.ex_log_convex F a y y' w w' c c' hθ one_pos
  rw [ex_eq_exp_value F (by exact h), ex_eq_exp_value F (by exact h), ex_eq_exp_value F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem pair_value_convex_in_scale {τ u : Compatibility A} (h : (pair2 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair2 ((1 - θ) * s + θ * s') τ (u.scale_transfer_props ((1 - θ) * a + θ * a'))).eval3 F ≤
      (1 - θ) * (pair2 s τ (u.scale_transfer_props a)).eval3 F + θ * (pair2 s' τ (u.scale_transfer_props a')).eval3 F := by
  refine le_of_eq_of_le ?_ (eval_with_geometry_convex F (pair2 0 τ u) h (pair2 s τ (u.scale_transfer_props a)).y
      (pair2 s' τ (u.scale_transfer_props a')).y
    (pair2 s τ (u.scale_transfer_props a)).wt (pair2 s' τ (u.scale_transfer_props a')).wt (pair2 s τ
        (u.scale_transfer_props a)).w0 (pair2 s' τ (u.scale_transfer_props a')).w0 hθ)
  congr 1
  simp only [pair2, contract2, WeightedTensor.up, WeightedTensor.withGeometry, Compatibility.scale_transfer_props]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end AuxiliaryTheory.PlanarValuation.BoostedLimit
