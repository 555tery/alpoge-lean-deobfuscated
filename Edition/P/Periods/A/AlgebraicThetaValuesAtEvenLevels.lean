/- Reading edition
Uses fourth-power identities and scalar diagonal periods to construct number-field
realizations at every positive even level, with infinitely many coordinate ratios in
positive dimension.
-/

import P.Periods.T.ThetaDerivativesAndDivisionHeights

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

theorem algebraic_of_fourth_power_relations {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem theta_fourth_power_expansion (h : IsPeriodMatrix Ω) : ∃ c : BoundedCoordinatePair ν 2 → ℂ,
    (∀ x, Fintype.card (BoundedCoordinatePair ν 2) * theta7 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * thetaCoordinate2 2 Ω x b) ∧
      ∀ b, c b * theta7 Ω (boundedToRealPair b) = ∑ d : BoundedCoordinatePair ν 2,
        expPiI (-2 * symplecticPairing3 (boundedToRealPair b) (integerToRealPair (integerRepresentatives d))) *
          (expPiI ((integerRepresentatives d).1 ⬝ᵥ (integerRepresentatives d).2 : ℤ) * theta7 Ω
          (boundedToRealPair d) ^ 4) := by
  have holomorphic : IsThetaForm Ω 1 fun x => theta7 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using balanced_theta_product_holomorphic h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using torsion_fourier_sum_eq_smul_theta (m := 2) h even_two holomorphic fun l => funext fun x => by
    rw [twisted_translate, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, theta_add_integral_pair h, ← exp_pi_i_int,
      ← exp_pi_i_add, mul_pow, ← mul_assoc, ← zpow_natCast (expPiI _), ← expPiI_intCast_mul, ← exp_pi_i_add,
      exp_pi_i_eq_of_add_two_int (t := 0) (2 * (l.1 ⬝ᵥ l.2)), exp_pi_i_zero, one_mul]
    rw [symplectic_smul_left, symplectic_smul_right]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (sum_torsion_fourier_sum (m := 2) (F := fun x => theta7 Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        theta_coord_eq_translate h x b ▸ congrFun (hc b) x))
  · simpa [torsionFourierSum, signedLatticeTranslate, twisted_translate, real_symplectic_zero_right, exp_pi_i_zero,
      torsion_point_eq_inv_smul_lattice] using (congrFun (hc b) 0).symm

theorem isAlgebraic_thetaNullValue_div (h : IsPeriodMatrix Ω) {κ : ℂ} (hNonzero55 : κ ≠ 0) (alg : ∀ d : BoundedCoordinatePair ν 2,
    IsAlgebraic ℚ (theta7 Ω (boundedToRealPair d) / κ))
    (odd : ∀ b : BoundedCoordinatePair ν 2, theta7 Ω (boundedToRealPair b) = 0 → ∀ x,
      thetaCoordinate2 2 Ω (-x) b = -thetaCoordinate2 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : BoundedCoordinatePair ν M) : IsAlgebraic ℚ (thetaNullValue M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := theta_fourth_power_expansion h
  have card : (Fintype.card (BoundedCoordinatePair ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * theta7 Ω (boundedToRealPair b) / κ ^ 4 /
    (theta7 Ω (boundedToRealPair b) / κ) / ((2 * Fintype.card (BoundedCoordinatePair ν 2) : ℕ) : ℂ)
  have mul_mul_inv_mul_cancel : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * expPiI (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using isAlgebraic_torsion_pairing_phase (torsion_point_is_torsion b)
          (lattice_cast_is_torsion (integerRepresentatives d)) (-2))
        (IsAlgebraic.mul (by
          simpa using isAlgebraic_exp_pi_i_rat ((integerRepresentatives d).1 ⬝ᵥ (integerRepresentatives d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← expPiI_intCast_mul]
      simpa using isAlgebraic_exp_pi_i_rat (n * (1 / M ^ (2 : ℕ)))
  refine algebraic_of_fourth_power_relations (α := BoundedCoordinatePair ν 2 ⊕ BoundedCoordinatePair ν 2) (y := fun r =>
    thetaNullValue M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using exists_theta_torsion_eq_thetaNull h M₀ hM ((2 : ℤ) • integerRepresentatives r)
  choose n₂ r₂ h₂ using exists_theta_torsion_eq_thetaNull h M₀ hM ((-2 : ℤ) • integerRepresentatives r)
  rw [scaledLatticePoint, lattice_cast_zsmul, smul_comm, ← torsion_point_eq_inv_smul_lattice] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • boundedToRealPair r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • boundedToRealPair r))
  rw [smul_neg, theta_neg2] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * expPiI (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * expPiI (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => mul_mul_inv_mul_cancel b _) fun b => mul_mul_inv_mul_cancel b _, ?_⟩
  have e : (thetaNullValue M Ω r / κ) ^ 4 = (Fintype.card (BoundedCoordinatePair ν 2) * theta7 Ω
    (boundedToRealPair r) ^ 4 + Fintype.card (BoundedCoordinatePair ν 2) * theta7 Ω
    (boundedToRealPair r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (BoundedCoordinatePair ν 2))) := by
    rw [thetaNullValue]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : theta7 Ω (boundedToRealPair b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem isPeriodMatrix_scalar_diagonal [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    IsPeriodMatrix (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem theta_diagonal_eq_prod {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : RealCoordinatePair ν, theta7 (diagonal fun _ => τ) a =
    c * ∏ i, theta7 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := isPeriodMatrix_scalar_diagonal (ν := Unit) h
  have h₂ := isPeriodMatrix_scalar_diagonal (ν := ν) h
  let T : ν → RealCoordinatePair ν →ₗ[ℝ] RealCoordinatePair Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, symplecticPairing3 (T i a) (T i b) = symplecticPairing3 a b :=
    fun a b => by simp [T, symplecticPairing3, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.exists_smul_theta_of_level_one (IsThetaForm.abelianProd h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.theta_is_theta_form) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, periodMap, complexifyVector, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (integerToRealPair l) = integerToRealPair (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [twisted_translate, map_add, e, theta_add_integral_pair h₁, ← exp_pi_i_int,
        ← exp_pi_i_add, Finset.prod_mul_distrib, ← exp_pi_i_sum,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (integerToRealPair l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.theta_ne_zero
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex Topology

def AlgebraicThetaPointsAbundant : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (AlgebraicThetaPoint g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def unitCharacteristic (s t : Fin 2) : BoundedCoordinatePair Unit 2 := (fun _ => s, fun _ => t)

noncomputable def thetaOneDim (s t : Fin 2) (τ : ℂ) : ℂ :=
  theta7 (diagonal fun _ : Unit => τ) (boundedToRealPair (unitCharacteristic s t))

variable {τ : ℂ}

theorem odd_thetaCoordinate_neg {Ω : Matrix Unit Unit ℂ} (h : IsPeriodMatrix Ω) (x : RealCoordinatePair Unit) :
    thetaCoordinate2 2 Ω (-x) (unitCharacteristic 1 1) = -thetaCoordinate2 2 Ω x (unitCharacteristic 1 1) := by
  have e : x + boundedToRealPair (unitCharacteristic 1 1) = -(-x + boundedToRealPair (unitCharacteristic 1 1)) + integerToRealPair
    (1, 1) := by ext <;> simp [unitCharacteristic, boundedToRealPair, integerToRealPair] <;> ring
  rw [theta_coord_eq_translate h, theta_coord_eq_translate h, twisted_translate, twisted_translate, e,
    theta_add_integral_pair h, theta_neg2, ← exp_pi_i_int, ← exp_pi_i_add, ← mul_assoc,
    ← exp_pi_i_add,
    ← neg_mul, ← neg_one_mul (expPiI _), ← zpow_one (-1 : ℂ), ← exp_pi_i_int,
      ← exp_pi_i_add, exp_pi_i_eq_of_add_two_int (-1)]
  simp [symplecticPairing3, unitCharacteristic, boundedToRealPair, integerToRealPair, dotProduct]
  ring

theorem theta_odd_zero_and_jacobi_quartic (h : 0 < τ.im) :
    thetaOneDim 1 1 τ = 0 ∧ thetaOneDim 0 0 τ ^ 4 = thetaOneDim 1 0 τ ^ 4 + thetaOneDim 0 1 τ ^ 4 := by
  have h₁ := isPeriodMatrix_scalar_diagonal (ν := Unit) h
  have e : thetaOneDim 1 1 τ = 0 := by
    have := odd_thetaCoordinate_neg h₁ 0
    rw [neg_zero, theta_coord_eq_translate h₁, twisted_translate, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (exp_pi_i_ne_zero _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := theta_fourth_power_expansion h₁
  have e₁ := hc (unitCharacteristic 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * thetaOneDim 1 1 τ = ∑ s, ∑ t,
    expPiI (-2 * symplecticPairing3 (boundedToRealPair (unitCharacteristic 1 1))
    (integerToRealPair (integerRepresentatives (unitCharacteristic s t)))) *
    (expPiI ((integerRepresentatives (unitCharacteristic s t)).1 ⬝ᵥ (integerRepresentatives (unitCharacteristic s t)).2 : ℤ) * thetaOneDim s t
      τ ^ 4) at e₁
  have p : expPiI 1 = -1 := by simpa using exp_pi_i_int 1
  have m : expPiI (-1) = -1 := by simpa using exp_pi_i_int (-1)
  simp [e, symplecticPairing3, unitCharacteristic, boundedToRealPair, integerToRealPair, integerRepresentatives, dotProduct,
    exp_pi_i_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem thetaOneDim_eq_tsum (s : Fin 2) : thetaOneDim s 0 τ = ∑' l :
    Unit → ℤ, expPiI ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [thetaOneDim, ← jets_none_eq_theta_char (isSymm_diagonal _), jets2]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [unitCharacteristic, boundedToRealPair, complexifyVector, dotProduct, mulVec]
  ring

private theorem thetaOneDim_add_two (s : Fin 2) :
    thetaOneDim s 0 (τ + 2) = expPiI ((s : ℕ) ^ 2 / 2) * thetaOneDim s 0 τ := by
  rw [thetaOneDim_eq_tsum, thetaOneDim_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← exp_pi_i_add]
  exact exp_pi_i_eq_of_add_two_int (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem thetaOneDim_I_ne_zero (s : Fin 2) : thetaOneDim s 0 I ≠ 0 := by
  have h := summable_norm_jet_terms (isPeriodMatrix_scalar_diagonal (ν := Unit) (τ := I) (by
    simp)).2 (boundedToRealPair (unitCharacteristic s 0)) none
  simp only [Option.elim, one_mul, norm_term] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [thetaOneDim_eq_tsum, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [expPiI, ofReal_exp]
  congr 1
  simp [unitCharacteristic, boundedToRealPair, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem analyticOnNhd_thetaOneDim (s t : Fin 2) :
    AnalyticOnNhd ℂ (thetaOneDim s t) {τ | 0 < τ.im} := by
  have := analyticOnNhd_jets (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (isPeriodMatrix_scalar_diagonal h).2) (boundedToRealPair (unitCharacteristic s t)) none
  simp only [jets_none_eq_theta_char (isSymm_diagonal _)] at this
  exact this

theorem theta_ratio_image_mem_nhds :
    (fun τ => thetaOneDim 1 0 τ / thetaOneDim 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (thetaOneDim 1 0 I / thetaOneDim 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analyticOnNhd_thetaOneDim
  have n := thetaOneDim_I_ne_zero
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := thetaOneDim 1 0 I / thetaOneDim 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [thetaOneDim_add_two] at e₁
  obtain ⟨k, hk⟩ := is_integer_of_exp_two_pi_i_eq_one (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [exp_pi_i_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem dense_algebraic_complex : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem exists_algebraic_theta_point_of_ratio (h : 0 < τ.im) (alg : IsAlgebraic ℚ (thetaOneDim 1 0 τ / thetaOneDim 0 0 τ))
    (ne : (thetaOneDim 1 0 τ / thetaOneDim 0 0 τ) ^ 5 ≠ thetaOneDim 1 0 τ / thetaOneDim 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := isPeriodMatrix_scalar_diagonal (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_odd_zero_and_jacobi_quartic h
  obtain ⟨n₁, n₀⟩ : thetaOneDim 1 0 τ ≠ 0 ∧ thetaOneDim 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (thetaOneDim 0 1 τ / thetaOneDim 0 0 τ) ^ 4 = 1 - (thetaOneDim 1 0 τ / thetaOneDim 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (thetaOneDim s t τ / thetaOneDim 0 0 τ) ∧
    (thetaOneDim s t τ = 0 → unitCharacteristic s t = unitCharacteristic 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination thetaOneDim 1 0 τ / thetaOneDim 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := isAlgebraic_thetaNullValue_div h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = unitCharacteristic 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ odd_thetaCoordinate_neg h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := theta_diagonal_eq_prod (ν := Fin g) h
  let y := fun b : BoundedCoordinatePair (Fin g) M => ∏ i, thetaNullValue M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / thetaOneDim 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (expPiI (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (isAlgebraic_exp_pi_i_rat (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    isPeriodMatrix_scalar_diagonal h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, thetaOneDim 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [thetaNullValue, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem exists_tau_avoiding_finite_set {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ thetaOneDim 0 0 τ ≠ 0 ∧
    thetaOneDim 1 0 τ / thetaOneDim 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = diagonal fun _ =>
        τ := by
  have badLocus : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((dense_algebraic_complex.sdiff_finite badLocus).sdiff_finite hS).inter_nhds_nonempty theta_ratio_image_mem_nhds
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => exists_algebraic_theta_point_of_ratio h alg ne g⟩

theorem algebraic_theta_points_abundant : AlgebraicThetaPointsAbundant := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := exists_tau_avoiding_finite_set Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := exists_tau_avoiding_finite_set hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, hNonzero55, hκ⟩ := z.hMatches
  obtain ⟨c, c₀, hc⟩ := theta_diagonal_eq_prod (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (thetaOneDim s 0 τ * ∏ _ : Fin g, thetaOneDim 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, thetaNullValue, hc, Fin.prod_univ_succ]
    simp [thetaOneDim, boundedToRealPair, unitCharacteristic, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ hNonzero55, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end Reduction24

end
