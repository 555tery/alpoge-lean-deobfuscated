/- Reading edition
Proves nonvanishing of even-level theta coordinates and uses translated theta products to
show that level-two coordinates separate lattice classes and detect nonzero tangent
directions.
-/

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import P.ExplicitBounds.T.ThetaProductsAndCharacterRigidity

namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix Topology

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

theorem dense_nonzero_of_holomorphic_section (h : IsPeriodMatrix Ω) {k : ℝ} {F : RealCoordinatePair n →
    ℂ} (hF : IsThetaForm Ω k F) (hn : F ≠ 0) :
    Dense {x | F x ≠ 0} := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨f, hf, e⟩ := hF
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hn (funext fun a => by simp [e])
  have := (dense_nonzero_of_differentiable hf hfNe).preimage P.toHomeomorph.isOpenMap
  convert this using 1
  ext x
  simp [e, exp_pi_i_ne_zero2, hP]

theorem isOpen_theta_translate_ne_zero (h : IsPeriodMatrix Ω) (a : RealCoordinatePair n) :
    IsOpen {x | theta7 Ω (a + x) ≠ 0} :=
  isOpen_ne_fun (h.theta_is_theta_form.continuous2.comp (by fun_prop)) continuous_const

theorem dense_theta_translate_ne_zero (h : IsPeriodMatrix Ω) (a : RealCoordinatePair n) :
    Dense {x | theta7 Ω (a + x) ≠ 0} :=
  (dense_nonzero_of_holomorphic_section h h.theta_is_theta_form
    h.theta_ne_zero).preimage (Homeomorph.addLeft a).isOpenMap

theorem IsPeriodMatrix.theta_coordinates_ne_zero (h : IsPeriodMatrix Ω) (hm : Even m) (h0 : m ≠ 0)
    (a : RealCoordinatePair n) : thetaCoordinates m Ω a ≠ 0 := by
  intro hArg
  set y := (m / 2 : ℝ) • a with hy
  obtain ⟨u, u1, hLeMul3⟩ :=
    ((dense_theta_translate_ne_zero h y).inter_of_isOpen_left (dense_theta_translate_ne_zero h (-y))
    (isOpen_theta_translate_ne_zero h y)).nonempty
  obtain ⟨e, he⟩ := balanced_theta_product_expansion h hm h0 (a := u) (b := u) (c := -u) (d := -u) (by
    abel)
  have := he a
  rw [hArg, ← hy] at this
  have hLeU : theta7 Ω (y + -u) ≠ 0 := by
    rw [← theta_neg2, show -(y + -u) = -y + u by abel]
    exact hLeMul3
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero u1 u1) hLeU) hLeU this.symm

omit [Fintype n] in
theorem lattice_cast_single_left (i : n) :
    integerToRealPair (Pi.single i 1, 0) = ((Pi.single i 1, 0) : RealCoordinatePair n) := by
  ext j
  · by_cases e : j = i
    · subst e; simp [integerToRealPair]
    · simp [integerToRealPair, e]
  · simp [integerToRealPair]

omit [Fintype n] in
theorem lattice_cast_single_right (i : n) :
    integerToRealPair (0, Pi.single i 1) = ((0, Pi.single i 1) : RealCoordinatePair n) := by
  ext j
  · simp [integerToRealPair]
  · by_cases e : j = i
    · subst e; simp [integerToRealPair]
    · simp [integerToRealPair, e]

theorem linear_eq_zero_of_lattice_zero {N : RealCoordinatePair n →ₗ[ℝ] ℝ} (hN : ∀ l,
    N (integerToRealPair l) = 0) : N = 0 := by
  apply LinearMap.prod_ext
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lattice_cast_single_left] using hN (Pi.single i 1, 0)
  · apply LinearMap.pi_ext'
    intro i
    ext
    simpa [lattice_cast_single_right] using hN (0, Pi.single i 1)

theorem norm_exp_pi_i_real (r : ℝ) : ‖expPiI r‖ = 1 := by
  rw [expPiI, show (Real.pi : ℂ) * I * r = ((Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem is_integer_of_exp_two_pi_i_eq_one {r : ℝ} (h : expPiI ((2 * r : ℝ) : ℂ) = 1) :
    ∃ k : ℤ, r = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have p : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by simp) I_ne_zero
  have : (r : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ p
    push_cast at hk
    linear_combination hk / 2
  exact_mod_cast this

theorem translated_theta_add_lattice (h : IsPeriodMatrix Ω) (a w : RealCoordinatePair n) (l : (n →
    ℤ) × (n → ℤ)) :
    twisted_translate 1 a (theta7 Ω) (w + integerToRealPair l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI
      (-(symplecticPairing3 (integerToRealPair l) w : ℝ)) *
      expPiI ((2 * symplecticPairing3 a (integerToRealPair l) : ℝ) : ℂ) * twisted_translate 1 a
        (theta7 Ω) w := by
  simp only [twisted_translate, add_right_comm w (integerToRealPair l), theta_add_integral_pair h]
  have e : expPiI ((1 : ℝ) * symplecticPairing3 a (w + integerToRealPair l)) * expPiI
    (-(symplecticPairing3 (integerToRealPair l) (w + a) : ℝ)) =
      expPiI (-(symplecticPairing3 (integerToRealPair l) w : ℝ)) * expPiI
        ((2 * symplecticPairing3 a (integerToRealPair l) : ℝ) : ℂ) * expPiI
        ((1 : ℝ) * symplecticPairing3 a w) := by
    rw [← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add]
    congr 1
    rw [real_symplectic_add_right, real_symplectic_add_right, real_symplectic_skew (integerToRealPair l) a]
    push_cast
    ring
  linear_combination ((-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * theta7 Ω (w + a)) * e

omit [DecidableEq n] in
theorem four_translate_product_of_sum_zero (a : RealCoordinatePair n) {x y z w : RealCoordinatePair n}
    (hs : x + y + z + w = 0) :
    twisted_translate 1 a (theta7 Ω) x * twisted_translate 1 a (theta7 Ω) y * twisted_translate 1 a
      (theta7 Ω) z * twisted_translate 1 a (theta7 Ω) w =
      theta7 Ω (a + x) * theta7 Ω (a + y) * theta7 Ω (a + z) * theta7 Ω (a + w) := by
  have e : expPiI ((1 : ℝ) * symplecticPairing3 a x) * expPiI ((1 : ℝ) * symplecticPairing3 a y) * expPiI
    ((1 : ℝ) * symplecticPairing3 a z) *
      expPiI ((1 : ℝ) * symplecticPairing3 a w) = 1 := by
    simp only [ofReal_one, one_mul]
    rw [← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← real_symplectic_add_right, ← real_symplectic_add_right, ← real_symplectic_add_right, hs, real_symplectic_zero_right]
    simp [exp_pi_i_zero]
  simp only [twisted_translate, add_comm _ a]
  linear_combination (theta7 Ω (a + x) * theta7 Ω (a + y) * theta7 Ω (a + z) * theta7 Ω
    (a + w)) * e

theorem IsPeriodMatrix.lattice_congruent_of_theta_two_smul (h : IsPeriodMatrix Ω)
    {a a' : RealCoordinatePair n} {c : ℂ} (k : thetaCoordinates 2 Ω a = c • thetaCoordinates 2 Ω a') :
    ∃ l, a = a' + integerToRealPair l := by
  classical
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have c0 : c ≠ 0 := by
    rintro rfl
    exact h.theta_coordinates_ne_zero even_two two_ne_zero a (by simpa using k)
  set F := twisted_translate 1 a (theta7 Ω) with hF
  set G := twisted_translate 1 a' (theta7 Ω) with hG
  set S : Set (RealCoordinatePair n) :=
    {x | theta7 Ω (a + x) ≠ 0} ∩ {x | theta7 Ω (a' + x) ≠ 0} with hS
  have ho : IsOpen S :=
    (isOpen_theta_translate_ne_zero h a).inter (isOpen_theta_translate_ne_zero h a')
  have hd : Dense S :=
    (dense_theta_translate_ne_zero h a).inter_of_isOpen_left (dense_theta_translate_ne_zero h a')
    (isOpen_theta_translate_ne_zero h a)
  have hFirstFamily : ∀ x ∈ S, F x ≠ 0 := fun x hx =>
    mul_ne_zero (exp_pi_i_ne_zero2 _) (by rw [add_comm]; exact hx.1)
  have hG7 : ∀ x ∈ S, G x ≠ 0 := fun x hx =>
    mul_ne_zero (exp_pi_i_ne_zero2 _) (by rw [add_comm]; exact hx.2)
  let r : RealCoordinatePair n → ℂˣ := fun x =>
    if hx : x ∈ S then Units.mk0 (F x / G x) (div_ne_zero (hFirstFamily x hx) (hG7 x hx)) else 1
  have hr : ∀ x ∈ S, (r x : ℂ) = F x / G x := fun x hx => by simp only [r, dite_eq_left hx]; rfl
  obtain ⟨χ, C, hχ, hC⟩ :=
    exists_character_of_fourfold_product ho hd (h := r) (s₀ := 0) (c := Units.mk0 c c0) (by
    intro x hx y hy z hz w hw hs
    apply Units.ext
    simp only [Units.val_mul, hr _ hx, hr _ hy, hr _ hz, hr _ hw, Units.val_mk0]
    obtain ⟨e, he⟩ := balanced_theta_product_expansion h even_two two_ne_zero hs
    have e1 := he a
    have e2 := he a'
    simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      one_smul] at e1 e2
    rw [← four_translate_product_of_sum_zero _ hs] at e1 e2
    have e3 : F x * F y * F z * F w = c * (G x * G y * G z * G w) := by
      rw [hF, hG, ← e1, ← e2, k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have := hG7 x hx
    have := hG7 y hy
    have := hG7 z hz
    have := hG7 w hw
    field_simp
    linear_combination e3)
  let X : RealCoordinatePair n → ℂ := fun x => χ x
  have hXNe : ∀ x, X x ≠ 0 := fun x => (χ x).ne_zero
  have hXAdd : ∀ x y, X (x + y) = X x * X y := fun x y => by simp only [X, hχ, Units.val_mul]
  have hXEq : ∀ x ∈ S, X x = F x / G x / C := fun x hx => by
    rw [← hr x hx, hC x hx]
    simp [X]
  have hXZero : X 0 = 1 := by
    have := hXAdd 0 0
    rw [add_zero] at this
    exact (mul_right_eq_self₀.1 this.symm).resolve_right (hXNe 0)
  obtain ⟨f, hf, hEq6⟩ := h.theta_is_theta_form.twisted_translate h a
  obtain ⟨g, hg, eg⟩ := h.theta_is_theta_form.twisted_translate h a'
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ (fun z => X (P.symm z)) (P w) := by
    have hGPNe : g (P w) ≠ 0 := by
      have := hG7 w hw
      rw [hG, eg, ← hP] at this
      exact right_ne_zero_of_mul this
    have : DifferentiableAt ℂ (fun z => f z * (g z)⁻¹ * (C : ℂ)⁻¹) (P w) :=
      ((hf _).mul ((hg _).inv hGPNe)).mul_const _
    apply this.congr_of_eventuallyEq
    have : ∀ᶠ z in 𝓝 (P w), P.symm z ∈ S :=
      P.symm.continuous.continuousAt.eventually (ho.mem_nhds (by simpa using hw))
    filter_upwards [this] with z hz
    rw [hXEq _ hz, hF, hG, hEq6, eg, mul_div_mul_left _ _ (exp_pi_i_ne_zero2 _), ← hP,
      P.apply_symm_apply,
      div_eq_mul_inv, div_eq_mul_inv]
  have D2 : Differentiable ℂ fun z => X (P.symm z) := by
    intro z₀
    have : (fun z => X (P.symm z)) =
        fun z => X (P.symm (z + (P w - z₀))) * X (P.symm (z₀ - P w)) := by
      funext z
      rw [← hXAdd, ← map_add]
      congr 2
      abel
    rw [this]
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.comp (g := fun z => X (P.symm z)) z₀ (by simpa using D1) (by fun_prop)
  have hXCont : Continuous X := by
    have := D2.continuous.comp P.continuous
    convert this using 1
    funext x
    simp
  have pointMap : ∀ l,
    X (integerToRealPair l) = expPiI ((2 * symplecticPairing3 (a - a') (integerToRealPair l) : ℝ) : ℂ) := by
    intro l
    obtain ⟨u, u1, hLeMul3⟩ := (hd.inter_of_isOpen_left
      (hd.preimage (Homeomorph.addRight (integerToRealPair l)).isOpenMap) ho).nonempty
    have e1 := hXEq _ hLeMul3
    simp only [Homeomorph.coe_addRight] at e1
    rw [hXAdd, hXEq _ u1, hF, hG, translated_theta_add_lattice h, translated_theta_add_lattice h,
      ← hF, ← hG] at e1
    have e2 : expPiI ((2 * symplecticPairing3 a (integerToRealPair l) : ℝ) : ℂ) =
        expPiI ((2 * symplecticPairing3 (a - a') (integerToRealPair l) : ℝ) : ℂ) * expPiI
          ((2 * symplecticPairing3 a' (integerToRealPair l) : ℝ) : ℂ) := by
      rw [← exp_pi_i_add, ← ofReal_add, ← mul_add, ← real_symplectic_add_left, sub_add_cancel]
    rw [e2] at e1
    have := hFirstFamily u u1
    have := hG7 u u1
    have := C.ne_zero
    have := exp_pi_i_ne_zero2 (-(symplecticPairing3 (integerToRealPair l) u : ℝ))
    have := exp_pi_i_ne_zero2 ((2 * symplecticPairing3 a' (integerToRealPair l) : ℝ) : ℂ)
    have : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) ≠ 0 := zpow_ne_zero _ (by simp)
    field_simp at e1
    exact e1
  let N : RealCoordinatePair n →+ ℝ := AddMonoidHom.mk' (fun x => Real.log ‖X x‖) fun x y => by
    rw [hXAdd, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hXNe x)) (norm_ne_zero_iff.2 (hXNe y))]
  have hNCont : Continuous N := hXCont.norm.log fun x => norm_ne_zero_iff.2 (hXNe x)
  have hPos13 := linear_eq_zero_of_lattice_zero (N := (N.toRealLinearMap hNCont : RealCoordinatePair n →ₗ[ℝ] ℝ))
    fun l => by
    change Real.log ‖X (integerToRealPair l)‖ = 0
    rw [pointMap, norm_exp_pi_i_real, Real.log_one]
  have hXNorm : ∀ x, ‖X x‖ = 1 := fun x => by
    have : Real.log ‖X x‖ = 0 := LinearMap.congr_fun hPos13 x
    rw [← Real.exp_log (norm_pos_iff.2 (hXNe x)), this, Real.exp_zero]
  have hXOne : ∀ x, X x = 1 := fun x => by
    have := D2.apply_eq_apply_of_bounded
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset (by
        rintro _ ⟨z, rfl⟩
        simp [hXNorm])) (P x) (P 0)
    simpa [hXZero] using this
  have I : ∀ l, ∃ k : ℤ, symplecticPairing3 (a - a') (integerToRealPair l) = k :=
    fun l => is_integer_of_exp_two_pi_i_eq_one (by rw [← pointMap, hXOne])
  choose κ hκ using I
  refine ⟨(fun i => κ (0, Pi.single i 1), fun i => -κ (Pi.single i 1, 0)), ?_⟩
  ext i
  · have := hκ (0, Pi.single i 1)
    rw [lattice_cast_single_right] at this
    simp [symplecticPairing3] at this
    simp only [integerToRealPair, Prod.fst_add, Pi.add_apply]
    linarith
  · have := hκ (Pi.single i 1, 0)
    rw [lattice_cast_single_left] at this
    simp [symplecticPairing3] at this
    simp only [integerToRealPair, Prod.snd_add, Pi.add_apply]
    push_cast
    linarith

theorem analyticOnNhd_theta_series (h : IsPeriodMatrix Ω) :
    AnalyticOnNhd ℂ (thetaSeries3 Ω) Set.univ :=
  analytic_theta_series (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h

theorem exists_theta_two_four_product_coeffs (h : IsPeriodMatrix Ω) {a b c d : n →
    ℂ} (hs : a + b + c + d = 0) :
    ∃ e : BoundedCoordinatePair n 2 → ℂ, ∀ z, ∑ i, e i * holomorphicThetaCoordinates 2 Ω z i =
      thetaSeries3 Ω (z + a) * thetaSeries3 Ω (z + b) * thetaSeries3 Ω (z + c) * thetaSeries3 Ω
        (z + d) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨a, rfl⟩ := P.surjective a
  obtain ⟨b, rfl⟩ := P.surjective b
  obtain ⟨c, rfl⟩ := P.surjective c
  obtain ⟨d, rfl⟩ := P.surjective d
  have hs' : a + b + c + d = 0 := P.injective (by simpa using hs)
  obtain ⟨e, he⟩ := balanced_theta_product_expansion h even_two two_ne_zero hs'
  set K := expPiI (complexifyVector a.1 ⬝ᵥ P a + complexifyVector b.1 ⬝ᵥ P b + complexifyVector c.1 ⬝ᵥ P c +
    complexifyVector d.1 ⬝ᵥ P d) with hK
  have K0 : K ≠ 0 := exp_pi_i_ne_zero2 _
  refine ⟨fun i => K⁻¹ * e i, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := he x
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
    one_smul, h.theta_coords_eq_phase_smul, theta7, ← hP, map_add,
      Pi.smul_apply, smul_eq_mul, Prod.fst_add,
    complexify_vector_add] at e1
  have e2 : expPiI ((complexifyVector x.1 + complexifyVector a.1) ⬝ᵥ (P x + P a)) * expPiI
    ((complexifyVector x.1 + complexifyVector b.1) ⬝ᵥ (P x + P b)) *
      expPiI ((complexifyVector x.1 + complexifyVector c.1) ⬝ᵥ (P x + P c)) * expPiI
        ((complexifyVector x.1 + complexifyVector d.1) ⬝ᵥ (P x + P d)) =
      expPiI (2 ^ 2 * (complexifyVector x.1 ⬝ᵥ P x)) * K := by
    rw [hK, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add]
    congr 1
    have s1 : complexifyVector x.1 ⬝ᵥ P a + complexifyVector x.1 ⬝ᵥ P b + complexifyVector x.1 ⬝ᵥ P c +
      complexifyVector x.1 ⬝ᵥ P d = 0 := by
      rw [← dotProduct_add, ← dotProduct_add, ← dotProduct_add, hs, dotProduct_zero]
    have s2 : complexifyVector a.1 ⬝ᵥ P x + complexifyVector b.1 ⬝ᵥ P x + complexifyVector c.1 ⬝ᵥ P x +
      complexifyVector d.1 ⬝ᵥ P x = 0 := by
      rw [← add_dotProduct, ← add_dotProduct, ← add_dotProduct, ← complexify_vector_add,
        ← complexify_vector_add,
        ← complexify_vector_add, ← Prod.fst_add, ← Prod.fst_add, ← Prod.fst_add, hs']
      simp [complexifyVector, dotProduct]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s1 + s2
  have hCastNonneg2 := exp_pi_i_ne_zero2 (2 ^ 2 * (complexifyVector x.1 ⬝ᵥ P x))
  apply mul_left_cancel₀ (mul_ne_zero hCastNonneg2 K0)
  have e3 : expPiI (2 ^ 2 * (complexifyVector x.1 ⬝ᵥ P x)) * K * ∑ i,
    K⁻¹ * e i * holomorphicThetaCoordinates 2 Ω (P x) i =
      ∑ i, e i * (expPiI (2 ^ 2 * (complexifyVector x.1 ⬝ᵥ P x)) * holomorphicThetaCoordinates 2 Ω
        (P x) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e3, e1, ← e2]
  ring

theorem theta_series_period_shift (h : IsPeriodMatrix Ω) (l : (n → ℤ) × (n → ℤ)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z,
    thetaSeries3 Ω (z + periodMap Ω (integerToRealPair l)) = κ * expPiI
      (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ z)) * thetaSeries3 Ω z := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  refine ⟨(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI (-(complexifyVector (integerToRealPair l).1 ⬝ᵥ P
    (integerToRealPair l))),
    mul_ne_zero (zpow_ne_zero _ (by simp)) (exp_pi_i_ne_zero2 _), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := P.surjective z
  have e1 := theta_add_integral_pair h l x
  generalize integerToRealPair l = y at e1 ⊢
  simp only [theta7, ← hP, map_add, Prod.fst_add, complexify_vector_add] at e1
  have s : complexifyVector x.1 ⬝ᵥ P y = complexifyVector y.1 ⬝ᵥ P x - (symplecticPairing3 y x : ℝ) := by
    have : complexifyVector x.1 ⬝ᵥ Ω *ᵥ complexifyVector y.1 = complexifyVector y.1 ⬝ᵥ Ω *ᵥ complexifyVector
      x.1 := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1.eq]
    have c1 : ∀ u v : n → ℝ, complexifyVector u ⬝ᵥ complexifyVector v = ((u ⬝ᵥ v : ℝ) : ℂ) :=
      fun u v => by
      simp [complexifyVector, dotProduct]
    simp only [hP, periodMap, dotProduct_add, this, c1, symplecticPairing3]
    rw [dotProduct_comm x.1]
    push_cast
    ring
  have e2 : expPiI ((complexifyVector x.1 + complexifyVector y.1) ⬝ᵥ (P x + P y)) * expPiI
    (-(complexifyVector y.1 ⬝ᵥ P y)) *
      expPiI (-2 * (complexifyVector y.1 ⬝ᵥ P x)) = expPiI (-(symplecticPairing3 y x : ℝ)) * expPiI
        (complexifyVector x.1 ⬝ᵥ P x) := by
    rw [← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add]
    congr 1
    simp only [add_dotProduct, dotProduct_add]
    linear_combination s
  apply mul_left_cancel₀ (exp_pi_i_ne_zero2 ((complexifyVector x.1 + complexifyVector y.1) ⬝ᵥ
    (P x + P y)))
  rw [← hP, e1]
  linear_combination (-(-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * thetaSeries3 Ω (P x)) * e2

omit [DecidableEq n] in
theorem hasDerivAt_affine_line_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (n → ℂ) → F}
    (hf : Differentiable ℂ f) (z a t : n → ℂ) :
    HasDerivAt (fun s : ℂ => f (z + s • t + a)) (fderiv ℂ f (z + a) t) 0 := by
  have := (hf (z + a)).hasFDerivAt.hasLineDerivAt t
  simp only [add_right_comm z _ a]
  exact this

theorem IsPeriodMatrix.eq_zero_of_theta_two_deriv_smul (h : IsPeriodMatrix Ω) {z t : n → ℂ} {c : ℂ}
    (k : fderiv ℂ (holomorphicThetaCoordinates 2 Ω) z t = c • holomorphicThetaCoordinates 2 Ω z) : t = 0 := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have hAnalytic2 := analyticOnNhd_theta_series h
  have hDelta5 : Differentiable ℂ (thetaSeries3 Ω) := differentiableOn_univ.1 hAnalytic2.differentiableOn
  have coordWeight : Differentiable ℂ (holomorphicThetaCoordinates 2 Ω) := differentiableOn_univ.1
    (analytic_theta_coordinates (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z =>
      z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  let D : (n → ℂ) → ℂ := fun w => fderiv ℂ (thetaSeries3 Ω) w t
  have hDDiff : Differentiable ℂ D :=
    (differentiableOn_univ.1 hAnalytic2.fderiv.differentiableOn).clm_apply (differentiable_const _)
  have hPos14 : thetaSeries3 Ω ≠ 0 :=
    fun e => h.theta_ne_zero (funext fun a => by simp [theta7, e])
  have hd := dense_nonzero_of_differentiable hDelta5 hPos14
  have ho : IsOpen {w | thetaSeries3 Ω w ≠ 0} := isOpen_ne_fun hDelta5.continuous continuous_const
  obtain ⟨χ, C, hχ, hC⟩ := exists_character_of_fourfold_product ho hd
    (h := fun w => Multiplicative.ofAdd (D w / thetaSeries3 Ω w)) (s₀ := z + z + z + z)
    (c := Multiplicative.ofAdd c) (by
    intro x hx y hy u hu w hw hs
    obtain ⟨e, he⟩ :=
      exists_theta_two_four_product_coeffs h (a := x - z) (b := y - z) (c := u - z) (d := w - z)
      (by rw [← sub_eq_zero.2 hs]; abel)
    have l1 := (((hasDerivAt_affine_line_zero hDelta5 z (x - z) t).fun_mul (hasDerivAt_affine_line_zero hDelta5 z
      (y - z) t)).fun_mul
      (hasDerivAt_affine_line_zero hDelta5 z (u - z) t)).fun_mul (hasDerivAt_affine_line_zero hDelta5 z (w - z) t)
    have routing_lower_bound := hasDerivAt_affine_line_zero coordWeight z 0 t
    simp only [add_zero, k] at routing_lower_bound
    have routing_index_count_le_two_pow_T := HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => (hasDerivAt_pi.1 routing_lower_bound i).const_mul (e i)
    simp only [he] at routing_index_count_le_two_pow_T
    have routing_cost_le_q_mul_overflow := l1.unique routing_index_count_le_two_pow_T
    have overflow_le_bucket_capacity : ∑ i, e i * (c • holomorphicThetaCoordinates 2 Ω z) i = c * ∑ i,
      e i * holomorphicThetaCoordinates 2 Ω z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [overflow_le_bucket_capacity, he] at routing_cost_le_q_mul_overflow
    simp only [zero_smul, add_zero, add_sub_cancel] at routing_cost_le_q_mul_overflow
    rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
    congr 1
    have hx' : thetaSeries3 Ω x ≠ 0 := hx
    have hy' : thetaSeries3 Ω y ≠ 0 := hy
    have hu' : thetaSeries3 Ω u ≠ 0 := hu
    have hw' : thetaSeries3 Ω w ≠ 0 := hw
    simp only [D]
    field_simp
    linear_combination routing_cost_le_q_mul_overflow)
  let N : (n → ℂ) →+ ℂ := AddMonoidHom.mk' (fun x => (χ x).toAdd) fun x y => by
    rw [hχ, toAdd_mul]
  have HasBoundedEqualityExpansion : ∀ w, thetaSeries3 Ω w ≠ 0 → N w = D w / thetaSeries3 Ω w - C.toAdd := fun w hw => by
    have := congrArg Multiplicative.toAdd (hC w hw)
    rw [toAdd_mul, toAdd_ofAdd] at this
    rw [this]
    simp [N]
  obtain ⟨w, hw⟩ := hd.nonempty
  have D1 : DifferentiableAt ℂ N w := by
    have : DifferentiableAt ℂ (fun w => D w * (thetaSeries3 Ω w)⁻¹ - C.toAdd) w :=
      ((hDDiff _).mul ((hDelta5 _).inv hw)).sub_const _
    apply this.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hw] with x hx
    rw [HasBoundedEqualityExpansion x hx, div_eq_mul_inv]
  have D2 : Differentiable ℂ N := by
    intro z₀
    have : (N : (n → ℂ) → ℂ) = fun x => N (x + (w - z₀)) + N (z₀ - w) := by
      funext x
      rw [← map_add]
      congr 1
      abel
    rw [this]
    refine DifferentiableAt.add_const _ ?_
    exact DifferentiableAt.comp (g := N) z₀ (by simpa using D1) (by fun_prop)
  have hNLinear : ∀ x, N x = fderiv ℂ N 0 x := fun x => by
    have a := (N.toRealLinearMap D2.continuous).hasFDerivAt (x := 0)
    have b := (D2 0).hasFDerivAt.restrictScalars ℝ
    have := HasFDerivAt.unique a b
    exact DFunLike.congr_fun this x
  have eventuallyDivisible : ∀ l, N (periodMap Ω (integerToRealPair l)) = Real.pi * I *
    (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ t)) := by
    intro l
    obtain ⟨κ, hKappa, hκ⟩ := theta_series_period_shift h l
    have l1 := hasDerivAt_affine_line_zero hDelta5 w (periodMap Ω (integerToRealPair l)) t
    have routing_lower_bound := hasDerivAt_affine_line_zero hDelta5 w 0 t
    simp only [add_zero] at routing_lower_bound
    have routing_index_count_le_two_pow_T : HasDerivAt (fun s : ℂ =>
      Real.pi * I * (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ (w + s • t))))
        (Real.pi * I * (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ t))) 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const
        (complexifyVector (integerToRealPair l).1 ⬝ᵥ t)).const_add
        (complexifyVector (integerToRealPair l).1 ⬝ᵥ w)).const_mul (-2)).const_mul (Real.pi * I)
    have routing_cost_le_q_mul_overflow := (routing_index_count_le_two_pow_T.cexp.const_mul κ).fun_mul routing_lower_bound
    simp only [hκ, expPiI] at l1
    have overflow_le_bucket_capacity := l1.unique routing_cost_le_q_mul_overflow
    simp only [zero_smul, add_zero] at overflow_le_bucket_capacity
    have hw' : thetaSeries3 Ω w ≠ 0 := hw
    have hWeightAux4 : thetaSeries3 Ω (w + periodMap Ω (integerToRealPair l)) ≠ 0 := by
      rw [hκ]
      exact mul_ne_zero (mul_ne_zero hKappa (exp_pi_i_ne_zero2 _)) hw'
    have e1 := HasBoundedEqualityExpansion _ hWeightAux4
    rw [map_add, HasBoundedEqualityExpansion _ hw', hκ] at e1
    simp only [D, overflow_le_bucket_capacity, expPiI] at e1
    have := Complex.exp_ne_zero (Real.pi * I * (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ w)))
    generalize cexp (Real.pi * I * (-2 * (complexifyVector (integerToRealPair l).1 ⬝ᵥ w))) = E at e1 this
    field_simp at e1
    apply mul_left_cancel₀ hw'
    linear_combination e1
  have hFderivZero : fderiv ℂ N 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro i
    ext
    have := eventuallyDivisible (0, Pi.single i 1)
    have e : periodMap Ω (integerToRealPair (0, Pi.single i 1)) = Pi.single i 1 := by
      rw [lattice_cast_single_right]
      funext j
      by_cases e : j = i
      · subst e; simp [periodMap, complexifyVector, mulVec, dotProduct]
      · simp [periodMap, complexifyVector, mulVec, dotProduct, e]
    rw [e, hNLinear, lattice_cast_single_right] at this
    simpa [complexifyVector, dotProduct] using this
  funext i
  have := eventuallyDivisible (Pi.single i 1, 0)
  rw [hNLinear, hFderivZero, lattice_cast_single_left] at this
  have e : complexifyVector (Pi.single i 1) ⬝ᵥ t = t i := by
    have : complexifyVector (Pi.single i 1) = Pi.single i 1 := by
      funext j
      by_cases e : j = i
      · subst e; simp [complexifyVector]
      · simp [complexifyVector, e]
    rw [this, single_one_dotProduct]
  simpa [e] using this

end ArithBounds.CoordinateBoundParameters
