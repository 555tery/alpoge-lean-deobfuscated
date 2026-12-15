/- Reading edition
Defines a twisted group action on matrices and proves that trace and adjoint preserving
ring automorphisms congruent to the identity modulo 16 are trivial.
-/

import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Matrix

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ} {E E' : Matrix κ κ ℤ} {k n : ℕ}
  (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2)

def twistedFormAction (s : G) : Matrix κ κ ProfiniteIntegers2 →+ Matrix κ κ ProfiniteIntegers2 :=
  .mk' (fun X => χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹)) fun X Y => by rw [mul_add, add_mul, smul_add]

theorem conjAction_apply (s : G) (X : Matrix κ κ ProfiniteIntegers2) : twistedFormAction ρ χ s X = χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹) := rfl

theorem twisted_form_action_mul (s u : G) (X : Matrix κ κ ProfiniteIntegers2) :
    twistedFormAction ρ χ (s * u) X = twistedFormAction ρ χ s (twistedFormAction ρ χ u X) := by
  simp only [conjAction_apply, _root_.mul_inv_rev, map_mul, transpose_mul, mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    mul_assoc]

theorem twisted_form_action_mul_right (s : G) (X Y : Matrix κ κ ProfiniteIntegers2) :
    twistedFormAction ρ χ s (X * Y) = twistedFormAction ρ χ s X * (ρ s * Y * ρ s⁻¹) := by
  simp only [conjAction_apply, Matrix.smul_mul, mul_assoc]
  rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem twisted_form_action_transpose_mul (s : G) (X Y : Matrix κ κ ProfiniteIntegers2) :
    twistedFormAction ρ χ s (Yᵀ * X) = (ρ s * Y * ρ s⁻¹)ᵀ * twistedFormAction ρ χ s X := by
  simp only [conjAction_apply, Matrix.mul_smul, transpose_mul, mul_assoc]
  rw [← mul_assoc (ρ s)ᵀ, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one, one_mul]

variable {ρ χ}

theorem similitude_iff_twisted_form_action {s : G} :
    ScalesPolarization (ρ s) (χ s) E E' ↔ E'.map (↑) = twistedFormAction ρ χ s (E.map (↑)) := by
  have cancel (a b : G) (h : a * b = 1) (X) : (ρ b)ᵀ * ((ρ a)ᵀ * X * ρ a) * ρ b = X := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← map_mul, h, map_one, transpose_one, one_mul, mul_one]
  rw [ScalesPolarization, conjAction_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact ⟨fun h => by rw [← h, cancel _ _ (mul_inv_cancel s)], fun h => by rw [h, cancel _ _ (inv_mul_cancel s)]⟩

omit [DecidableEq κ] in
theorem map_int_matrix_mul (X Y : Matrix κ κ ℤ) :
    (X * Y).map ((↑) : ℤ → ProfiniteIntegers2) = X.map ((↑) : ℤ → ProfiniteIntegers2) * Y.map ((↑) : ℤ → ProfiniteIntegers2) :=
  Matrix.map_mul (f := Int.castRingHom ProfiniteIntegers2)

theorem exists_centralizer_conjugation_action (h : ∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ IntertwinesGalois (ρ s) (ρ s) a a') :
    ∃ α : G →* RingAut (endomorphismRing j), ∀ s a, (α s a : Matrix κ κ ℤ).map (↑) =
      ρ s * (a : Matrix κ κ ℤ).map (↑) * ρ s⁻¹ := by
  let c : endomorphismRing j →+* Matrix κ κ ProfiniteIntegers2 := (Int.castRingHom ProfiniteIntegers2).mapMatrix.comp (endomorphismRing j).subtype
  have inj : Function.Injective c := fun a b e => Subtype.ext (ProfiniteIntegers2.map_injective12 e)
  have : ∀ s a, ∃ a', c a' = ρ s * c a * ρ s⁻¹ := fun s a => by
    obtain ⟨a', l, e⟩ := h s a (intertwines_self_iff_mem.2 a.2)
    refine ⟨⟨a', intertwines_self_iff_mem.1 l⟩, ?_⟩
    rw [show ρ s * c a = c ⟨a', intertwines_self_iff_mem.1 l⟩ * ρ s from e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  choose f hf using this
  let _ : MulSemiringAction G (endomorphismRing j) :=
    { smul := f
      one_smul a := inj ((hf 1 a).trans (by simp))
      mul_smul s u a := inj (show c (f _ _) = c (f s (f u a)) by simp [hf, mul_assoc])
      smul_zero s := inj ((hf s 0).trans (by simp))
      smul_add s a b := inj (show c (f _ _) = c (f s a + f s b) by simp [hf, mul_add, add_mul])
      smul_one s := inj ((hf s 1).trans (by simp [← map_mul]))
      smul_mul s a b := inj (show c (f _ _) = c (f s a * f s b) by
        simp only [hf, map_mul, mul_assoc]
        rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]) }
  exact ⟨MulSemiringAction.toRingAut G _, hf⟩

theorem det_ne_zero_of_pos_def_product (h : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : E.det ≠ 0 := fun e => by
  have := h.det_pos
  rw [det_mul, ← Int.cast_det, e] at this
  simp at this

theorem IsPolarizationForm.quadratic_packing_normal_form (h : IsPolarizationForm j E k) {s : G} (alt : E'ᵀ = -E')
    (pos : (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef) (e : ScalesPolarization (ρ s) (χ s) E E') : IsPolarizationForm j E' k := by
  obtain ⟨D, hD⟩ := h.exponent
  let c := (Int.castRingHom ProfiniteIntegers2).mapMatrix (m := κ)
  have inv : χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) * c E' = k • 1 := by
    rw [← mul_one (c E'), ← map_one ρ, ← mul_inv_cancel s, map_mul, Matrix.smul_mul, mul_assoc, ← mul_assoc (c E'),
      ← mul_assoc (ρ s)ᵀ, ← mul_assoc (ρ s)ᵀ, show (ρ s)ᵀ * c E' * ρ s = χ s • c E from e, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, mul_assoc, ← mul_assoc (c D), ← map_mul,
      hD, map_nsmul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  generalize χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) = X at inv
  have adj : c (k • E'.adjugate) = E'.det • X := by
    rw [map_nsmul, ← one_mul (c _), ← smul_mul_assoc, ← inv, mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one,
      mul_smul_comm, mul_one]
  choose Y hY using fun a b => ProfiniteIntegers2.int_dvd_of_coe_dvd (x := E'.det) (y := (k • E'.adjugate) a b)
    ⟨X a b, (congrFun₂ adj a b).trans (zsmul_eq_mul _ _)⟩
  refine ⟨alt, pos, of Y, smul_right_injective _ (det_ne_zero_of_pos_def_product pos) ?_⟩
  dsimp only
  rw [← smul_mul_assoc, show E'.det • of Y = k • E'.adjugate from (Matrix.ext hY).symm, smul_mul_assoc, adjugate_mul,
    smul_comm]

theorem IsPolarizationForm.of_dvd3 (h : IsPolarizationForm j E k) (d : k ∣ n) : IsPolarizationForm j E n := by
  obtain ⟨D, hD⟩ := h.exponent
  obtain ⟨m, rfl⟩ := d
  exact ⟨h.1, h.2, m • D, by rw [smul_mul_assoc, hD, smul_smul, mul_comm]⟩

theorem HasTraceDuality.of_dvd3 (h : HasTraceDuality j k) (d : k ∣ n) : HasTraceDuality j n := fun φ => by
  obtain ⟨m, rfl⟩ := d
  exact (h (m • φ)).imp fun b e a => (e a).trans (by simp [mul_assoc])

theorem IsPolarizationForm.aut_eq_one_of_congruent_mod_sixteen (h : IsPolarizationForm j E k) (k₀ : k ≠ 0) {α : RingAut (endomorphismRing j)}
    (trace : ∀ a, (α a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (adjoint : ∀ a b : endomorphismRing j, E * b = (a : Matrix κ κ ℤ)ᵀ * E → E * α b = (α a : Matrix κ κ ℤ)ᵀ * E)
    (trivial : ∀ a : endomorphismRing j, (a : Matrix κ κ ℤ).map ((↑) : ℤ → ZMod 16) = (α a : Matrix κ κ ℤ).map (↑)) :
    α = 1 := by
  obtain ⟨D, hD⟩ := h.exponent
  have hD' : E * D = k • 1 := smul_right_injective _ (det_ne_zero_of_pos_def_product h.positive) (by
    dsimp only
    rw [← mul_one (E * D), ← mul_smul_comm, smul_comm, ← mul_adjugate, mul_assoc, ← mul_assoc D, hD, smul_mul_assoc,
      one_mul, mul_smul_comm])
  refine RingEquiv.ext (isometry_eq_id_of_congruent (n := 16) (M := endomorphismRing j)
    (.mk' (fun a => .mk' (fun b => (D * (a : Matrix κ κ ℤ)ᵀ * E * b).trace) fun b c => by simp [mul_add])
      fun a b => by ext; simp [mul_add, add_mul]) (fun a b => h.trace_adjoint_symm k₀ hD _ _)
    (fun a a₀ => h.rosati_trace_pos k₀ hD a.2 fun e => a₀ (Subtype.ext e)) α.toAddMonoidHom (fun a b => ?_) (by decide)
    fun a => ?_)
  · have e : E * (D * (a : Matrix κ κ ℤ)ᵀ * E) = ((k • a : endomorphismRing j) : Matrix κ κ ℤ)ᵀ * E := by
      rw [← mul_assoc, ← mul_assoc, hD', smul_mul_assoc, one_mul, AddSubgroupClass.coe_nsmul, transpose_smul]
    have q := congrArg (D * ·) (adjoint _ ⟨_, h.mem_of_adjoint_relation h (k • a).2 e⟩ e)
    rw [← mul_assoc, hD, smul_mul_assoc, one_mul, map_nsmul, AddSubgroupClass.coe_nsmul (α a), transpose_smul,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc] at q
    have := trace (⟨_, h.mem_of_adjoint_relation h (k • a).2 e⟩ * b)
    rwa [map_mul, Subring.coe_mul, show (α _).1 = _ from Matrix.ext fun x y =>
      nsmul_right_injective k₀ (congrFun₂ q x y)] at this
  · choose Y hY using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub (a.1 x y) ((α a).1 x y) 16).1
      (congrFun₂ (trivial a) x y)
    have e : (16 : ℕ) • of Y = (α a - a : endomorphismRing j) := Matrix.ext fun x y => (nsmul_eq_mul _ _).trans (hY x y).symm
    exact ⟨⟨of Y, mem_of_nsmul_mem2 (n := 16) (by decide) (e ▸ (α a - a).2)⟩,
      eq_add_of_sub_eq' (Subtype.ext e.symm)⟩

theorem reduction_via_congruence_rigidity (h : AveragedPolarizationBound) : InvariantPolarizationBound := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun t => H (t + (16 ^ t) ^ t * 16), by fun_prop, fun κ G _ _ _ j ρ χ E t hκ dual right_base_of_compatible_forms ⟨conj, keep⟩ lin => ?_⟩
  obtain ⟨α, hα⟩ := exists_centralizer_conjugation_action lin
  choose F alt pos conj using conj
  have hF s := similitude_iff_twisted_form_action.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ProfiniteIntegers2) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint (γ s u) (a b : endomorphismRing j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := ProfiniteIntegers2.map_injective12 (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, hF, hF, twisted_form_action_mul, twisted_form_action_mul, ← hF, ← hF,
      ← twisted_form_action_mul_right, ← twisted_form_action_transpose_mul, ← transpose_map, ← map_int_matrix_mul, ← map_int_matrix_mul, e])
  let π : ProfiniteIntegers2 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 := Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := ProfiniteIntegers2.map_injective12 (by
    rw [hF, hF, twisted_form_action_mul, ← similitude_iff_twisted_form_action.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (right_base_of_compatible_forms.quadratic_packing_normal_form (alt 1) (pos 1) (conj 1)).aut_eq_one_of_congruent_mod_sixteen t.factorial_ne_zero (trace u)
      (fun a b e => by simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.of_dvd3 d)
    (by rintro ⟨s⟩; exact (right_base_of_compatible_forms.quadratic_packing_normal_form (alt s) (pos s) (conj s)).of_dvd3 d) (by rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => similitude_iff_twisted_form_action.2 ?_⟩
  change (Int.castRingHom ProfiniteIntegers2).mapMatrix _ = twistedFormAction ρ χ γ ((Int.castRingHom ProfiniteIntegers2).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → ProfiniteIntegers2) =
      twistedFormAction ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map (↑)) := by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hF, twisted_form_action_mul_right, twisted_form_action_transpose_mul]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (twisted_form_action_mul ρ χ γ s _).symm).trans (term (γ * s)).symm

end PeriodLatticeRealization
