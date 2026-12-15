/- Reading edition
Constructs a positive compatible complex structure, derives the period matrix
transformation under real symplectic maps and extends rational symplectic equivalences
continuously to real vectors.
-/

import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.P.PeriodicFourierIntegralsAndGaussianSums

namespace Jacobian2

open AbelianVarietyArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : ComplexSubfield} [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers}
  {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatCharSpace n)} {R : Finset (RatCharSpace n)} {F : V n → ℂ}
section
open Complex

theorem exists_positive_complex_structure (h : CellAssignment Ω) : ∃ J : V n → V n, (∀ a, remaining_condition Ω (J a) = Complex.I • remaining_condition Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_differential_equiv_rat
  choose J hIndexJ using fun a => E.surjective (Complex.I • remaining_condition Ω a)
  rw [hE] at hIndexJ
  have d := dotProduct_periodMap_swap h.1
  have im : ∀ a b : V n, (hcLe2 a.1 ⬝ᵥ remaining_condition Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [im_complexify_dotProduct, ← im_mulVec_complexify]
    simp [remaining_condition, hcLe2]
  refine ⟨J, hIndexJ, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hIndexJ, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (hcLe2 b.1 ⬝ᵥ remaining_condition Ω a - hcLe2 a.1 ⬝ᵥ remaining_condition Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [hIndexJ, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (hIndexJ a)).symm
    simpa [remaining_condition, a1, a2, hcLe2, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def firstPeriodBlock (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => remaining_condition Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def secondPeriodBlock (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => remaining_condition Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem symplectic_bijective {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem symplectic_period_transformation (h : CellAssignment Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (secondPeriodBlock Ω T₀).det ≠ 0 ∧ CellAssignment ((secondPeriodBlock Ω T₀)⁻¹ * firstPeriodBlock Ω T₀) ∧
      ∀ a, remaining_condition Ω (T₀ a) = secondPeriodBlock Ω T₀ *ᵥ remaining_condition ((secondPeriodBlock Ω T₀)⁻¹ * firstPeriodBlock Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (symplectic_bijective k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, hJSq, hJSymm, hPositive⟩ := exists_positive_complex_structure h
  obtain ⟨E, hE⟩ := h.exists_differential_equiv_rat
  let φ := T.trans E.toLinearEquiv
  have hPhiEq : ∀ a, φ a = remaining_condition Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [hPhiEq, hPhiEq, T.apply_symm_apply, hJSq]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have hSymCompat : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (hJSymm _ _).1, k], by rw [k', k', (hJSymm _ _).2]⟩
  have hSymPos : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ hPositive _ (by simpa using ha)
  have e : ∀ a : V n, φ a = firstPeriodBlock Ω T.toLinearMap *ᵥ hcLe2 a.1 + secondPeriodBlock Ω T.toLinearMap *ᵥ hcLe2 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [hPhiEq]
      ext i
      simp [firstPeriodBlock, secondPeriodBlock, mulVec, dotProduct, hcLe2, mul_comm]
  generalize firstPeriodBlock Ω T.toLinearMap = A, secondPeriodBlock Ω T.toLinearMap = N at e ⊢
  have c0 : hcLe2 (0 : n → ℝ) = 0 := QuasiPeriodic.realVecToComplex_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = hcLe2 (fun i => (v i).re) + Complex.I • hcLe2 fun i => (v i).im := by
        ext i
        simp [hcLe2, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have hZeroEq : ((0, y) : V n) = 0 := by_contra fun m => (hSymPos _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd hZeroEq
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ remaining_condition (N⁻¹ * A) a = φ a := fun a => by
    rw [remaining_condition, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [remaining_condition, hcLe2, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := hSymCompat (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (hPhiEq a).symm.trans (p a).symm⟩
  have := hSymPos (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem withTensor_add (a b : RatCharSpace n) : withTensor (a + b) = withTensor a + withTensor b := by ext <;> simp [withTensor]

omit [DecidableEq n] in
theorem sym_withTensor (a b : RatCharSpace n) : sym (withTensor a) (withTensor b) = hyPolar a b := by simp [sym, hyPolar, withTensor, dotProduct]

theorem denseRange_withTensor : DenseRange (withTensor : RatCharSpace n → V n) :=
  dense_isRat.mono fun _ => RationalLattice.exists_rational_preimage

theorem exists_real_symplectic_extension {T : RatCharSpace n ≃ₗ[ℚ] RatCharSpace n} (h : ∀ a b, hyPolar (T a) (T b) = hyPolar a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (withTensor a) = withTensor (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : RatCharSpace n →ₗ[ℚ] V n := (AddMonoidHom.mk' withTensor withTensor_add).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => withTensor (T (b' i)))
  have e : ∀ a, T' (withTensor a) = withTensor (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : withTensor (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [withTensor, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (withTensor (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRange_withTensor.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, sym_withTensor, sym_withTensor, h]

end Jacobian2
