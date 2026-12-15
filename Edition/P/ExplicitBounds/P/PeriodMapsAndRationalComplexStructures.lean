/- Reading edition
Defines theta model and period compatibility conditions, constructs positive complex
structures from Siegel matrices, and characterizes compatible rational maps by commutation
with rational components.
-/

import Mathlib.Algebra.Module.StablyFree.Basic
import P.ExplicitBounds.P.PeriodicFourierIntegralsAndGaussianSums
import P.ExplicitBounds.T.ThetaLatticeTranslationsAndAnalyticity

section

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def IsSignedThetaSection (Ω : Matrix n n ℂ) (L : AddSubgroup (RationalCoordinatePair n)) (F : RealCoordinatePair n → ℂ) :
    Prop :=
  IsThetaForm Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    twisted_translate 1 (rationalToRealPair b) F = ε • F

structure ArithmeticThetaData {M : AlgebraicIntermediateField} (E : ℚ → RationalAlgebraicClosure) (θ : RationalCoordinatePair n →
    RationalAlgebraicClosure) (Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)) :
    Prop where
  hThetaRel2 : ∀ r, 2 ≤ r → RationalThetaLaws r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, respectsThetaAndPairingOnTorsion E θ g.1 N U ∧ ∀ a : RationalCoordinatePair n,
    N • a ∈ integerLattice2 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  hPointwise27 : ∃ m, ∀ g : absoluteFixingGroup M, IsInertiaAboveBound m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  hcLe2 : ∀ e : RationalAlgebraicClosure →+* ℂ, ∃ Ω F, IsPeriodMatrix Ω ∧ IsSignedThetaSection Ω (integerLattice2 n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n,
    (∀ l ∈ integerLattice2 n, U l ∈ integerLattice2 n) ∧ ∀ a, N • a ∈ integerLattice2 n →
      e (θ a) = F (rationalToRealPair (U a)) ∧
      ∀ b, N • b ∈ integerLattice2 n →
        e (E (rationalSymplecticPairing a b)) = expPiI (rationalSymplecticPairing (U a) (U b))

structure ComplexThetaRealization (e : RationalAlgebraicClosure →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    RationalAlgebraicClosure) (θ : RationalCoordinatePair n → RationalAlgebraicClosure) : Prop where
  sg : IsPeriodMatrix Ω
  ex : ∀ t, e (E t) = expPiI t
  hFourier : ∀ a, theta7 Ω (rationalToRealPair a) = c * e (θ a)

end ArithBounds.CoordinateBoundParameters

end

namespace ArithBounds.CoordinateBoundParameters

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsPeriodCompatible (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : RationalCoordinatePair n → RationalCoordinatePair n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, periodMap Ω' (rationalToRealPair (φ a)) = N *ᵥ periodMap Ω
    (rationalToRealPair a)

end

end ArithBounds.CoordinateBoundParameters

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
open NumberField

structure ContinuousThetaAction {n : Type} [Fintype n] [DecidableEq n] {M : AlgebraicIntermediateField} (E : ℚ →
    RationalAlgebraicClosure) (θ : RationalCoordinatePair n → RationalAlgebraicClosure)
    (Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, respectsThetaAndPairingOnTorsion E θ g.1 N U ∧ ∀ a : RationalCoordinatePair n,
    N • a ∈ integerLattice2 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset RationalAlgebraicClosure, ∀ g : absoluteFixingGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure PeriodCompatiblePairingFamily {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n') (N : ℕ) : Prop where
  lin : ∀ i, IsPeriodCompatible Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, rationalSymplecticPairing (φ i a) (φ i b) = rationalSymplecticPairing a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ integerLattice2 n, N • φ i a ∈ integerLattice2 n'

end ArithBounds.CoordinateBoundParameters

end

end

section

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgebraicIntermediateField} [NumberField M] {E : ℚ →
    RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure}
  {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalCoordinatePair n)} {R : Finset (RationalCoordinatePair n)} {F : RealCoordinatePair n → ℂ}
section
open Complex

theorem exists_positive_complex_structure2 (h : IsPeriodMatrix Ω) :
    ∃ J : RealCoordinatePair n → RealCoordinatePair n, (∀ a, periodMap Ω (J a) = Complex.I • periodMap Ω a) ∧
    (∀ a b, symplecticPairing3 (J a) (J b) = symplecticPairing3 a b ∧
      symplecticPairing3 (J a) b = symplecticPairing3 (J b) a) ∧
      ∀ a ≠ 0, 0 < symplecticPairing3 (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_period_map_equiv
  choose J hIndexJ using fun a => E.surjective (Complex.I • periodMap Ω a)
  rw [hE] at hIndexJ
  have d := period_dot_swap_of_symm h.1
  have im : ∀ a b : RealCoordinatePair n,
    (complexifyVector a.1 ⬝ᵥ periodMap Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [im_complexify_dot_product, ← im_mul_vec_complexify]
    simp [periodMap, complexifyVector]
  refine ⟨J, hIndexJ, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hIndexJ, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (symplecticPairing3 (J a) (J b) : ℂ) = symplecticPairing3 a b + Complex.I *
      (symplecticPairing3 (J a) b - symplecticPairing3 (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (complexifyVector b.1 ⬝ᵥ periodMap Ω a - complexifyVector a.1 ⬝ᵥ periodMap Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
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
    simpa [periodMap, a1, a2, complexifyVector, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def firstPeriodBlock2 (T : RealCoordinatePair n → RealCoordinatePair n) : Matrix n n ℂ :=
  (Matrix.of fun j => periodMap Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def secondPeriodBlock2 (T : RealCoordinatePair n → RealCoordinatePair n) : Matrix n n ℂ :=
  (Matrix.of fun j => periodMap Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_symplectic {T : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n} (hs : ∀ a b,
    symplecticPairing3 (T a) (T b) = symplecticPairing3 a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [symplecticPairing3, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem symplectic_period_block_factorization (h : IsPeriodMatrix Ω)
    {T₀ : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n} (k : ∀ a b,
    symplecticPairing3 (T₀ a) (T₀ b) = symplecticPairing3 a b) :
    (secondPeriodBlock2 Ω T₀).det ≠ 0 ∧
      IsPeriodMatrix ((secondPeriodBlock2 Ω T₀)⁻¹ * firstPeriodBlock2 Ω T₀) ∧
      ∀ a, periodMap Ω (T₀ a) = secondPeriodBlock2 Ω T₀ *ᵥ periodMap
        ((secondPeriodBlock2 Ω T₀)⁻¹ * firstPeriodBlock2 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : RealCoordinatePair n ≃ₗ[ℝ] RealCoordinatePair n, T₀ = T :=
    ⟨.ofBijective T₀ (bijective_of_symplectic k), rfl⟩
  replace k : ∀ a b, symplecticPairing3 (T a) (T b) = symplecticPairing3 a b := k
  obtain ⟨J, hFirstCond, hSum8, hCubic⟩ := exists_positive_complex_structure2 h
  obtain ⟨E, hE⟩ := h.exists_period_map_equiv
  let φ := T.trans E.toLinearEquiv
  have hPhiEq11 : ∀ a, φ a = periodMap Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [hPhiEq11, hPhiEq11, T.apply_symm_apply, hFirstCond]
  have k' : ∀ a b, symplecticPairing3 (T.symm a) b = symplecticPairing3 a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have k2 : ∀ a b, symplecticPairing3 (K a) (K b) = symplecticPairing3 a b ∧
    symplecticPairing3 (K a) b = symplecticPairing3 (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (hSum8 _ _).1, k], by rw [k', k', (hSum8 _ _).2]⟩
  have hLower8 : ∀ a ≠ 0, 0 < symplecticPairing3 (K a) a := fun a ha => k' _ _ ▸ hCubic _ (by simpa using ha)
  have e : ∀ a : RealCoordinatePair n,
    φ a = firstPeriodBlock2 Ω T.toLinearMap *ᵥ complexifyVector a.1 + secondPeriodBlock2 Ω
    T.toLinearMap *ᵥ complexifyVector a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [hPhiEq11]
      ext i
      simp [firstPeriodBlock2, secondPeriodBlock2, mulVec, dotProduct, complexifyVector, mul_comm]
  generalize firstPeriodBlock2 Ω T.toLinearMap = A, secondPeriodBlock2 Ω T.toLinearMap = N at e ⊢
  have c0 : complexifyVector (0 : n → ℝ) = 0 := real_vector_cast_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = complexifyVector (fun i => (v i).re) + Complex.I • complexifyVector fun i =>
        (v i).im := by
        ext i
        simp [complexifyVector, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have hyPos : ((0, y) : RealCoordinatePair n) = 0 := by_contra fun m => (hLower8 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [symplecticPairing3])
      obtain rfl : y = 0 := congrArg Prod.snd hyPos
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ periodMap (N⁻¹ * A) a = φ a := fun a => by
    rw [periodMap, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [periodMap, complexifyVector, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := k2 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [symplecticPairing3, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (hPhiEq11 a).symm.trans (p a).symm⟩
  have := hLower8 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [symplecticPairing3] using this

end

omit [Fintype n] [DecidableEq n] in
theorem real_pair_cast_add (a b : RationalCoordinatePair n) :
    rationalToRealPair (a + b) = rationalToRealPair a + rationalToRealPair b := by ext <;> simp [rationalToRealPair]

omit [DecidableEq n] in
theorem symplectic_real_pair_cast (a b : RationalCoordinatePair n) :
    symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) = rationalSymplecticPairing a b := by
      simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]

theorem denseRange_real_pair_cast : DenseRange (rationalToRealPair : RationalCoordinatePair n → RealCoordinatePair n) :=
  dense_torsion_pairs.mono fun _ => exists_rational_pair_of_torsion

theorem exists_real_symplectic_extension2 {T : RationalCoordinatePair n ≃ₗ[ℚ] RationalCoordinatePair n} (h : ∀ a b,
    rationalSymplecticPairing (T a) (T b) = rationalSymplecticPairing a b) :
    ∃ T' : RealCoordinatePair n →L[ℝ] RealCoordinatePair n, (∀ a, T' (rationalToRealPair a) = rationalToRealPair (T a)) ∧ ∀ a b,
      symplecticPairing3 (T' a) (T' b) = symplecticPairing3 a b := by
  let r : RationalCoordinatePair n →ₗ[ℚ] RealCoordinatePair n :=
    (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => rationalToRealPair (T (b' i)))
  have e : ∀ a, T' (rationalToRealPair a) = rationalToRealPair (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : rationalToRealPair (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [rationalToRealPair, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (rationalToRealPair (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRange_real_pair_cast.induction_on₂ (p := fun x y =>
    symplecticPairing3 (T' x) (T' y) = symplecticPairing3 x y)
    (isClosed_eq (by unfold symplecticPairing3; fun_prop) (by
      unfold symplecticPairing3; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, symplectic_real_pair_cast, symplectic_real_pair_cast, h]

end ArithBounds.CoordinateBoundParameters

end

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : AlgebraicIntermediateField} [NumberField M]
  {E : ℚ → RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure} {Φ : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair n ⧸ integerLattice2 n)} {θ' : RationalCoordinatePair n' → RationalAlgebraicClosure}
  {Φ' : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n' ⧸ integerLattice2 n')} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def applyRatFunctional (l : ℝ →ₗ[ℚ] ℚ) : RealCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def ratPairToRealLinear : RationalCoordinatePair n →ₗ[ℚ] RealCoordinatePair n :=
  (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add).toRatLinearMap

omit [Fintype n] in
theorem apply_rat_functional_smul_cast (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : RationalCoordinatePair n) :
    applyRatFunctional l (t • rationalToRealPair a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [applyRatFunctional, rationalToRealPair, this]

omit [Fintype n] in
theorem eq_of_rat_functionals_eq {x y : RealCoordinatePair n} (h : ∀ l,
    applyRatFunctional l x = applyRatFunctional l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_compatible_integral_bases2 :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (RealCoordinatePair n)) (b' : Module.Basis (n ⊕ n) ℚ (RationalCoordinatePair n)),
    (∀ i, rationalToRealPair (b' i) = b i) ∧ ∀ a ∈ integerLattice2 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [rationalToRealPair, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := mem_lattice_iff_int_pair.1 ha
    rcases i with i | i <;> simp

theorem real_pair_induction {p : RealCoordinatePair n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • rationalToRealPair a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_integral_bases2 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_real_extension_commuting2 (φ : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n') :
    ∃ φ' : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n', (∀ a, φ' (rationalToRealPair a) = rationalToRealPair (φ a)) ∧
    ∀ l x, applyRatFunctional l (φ' x) = φ (applyRatFunctional l x) := by
  obtain ⟨b, b', e, -⟩ := exists_compatible_integral_bases2 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => rationalToRealPair (φ (b' i))) (rationalToRealPair a) = rationalToRealPair
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => rationalToRealPair (φ (b' i))).restrictScalars ℚ).comp ratPairToRealLinear)
    (f₂ := ratPairToRealLinear.comp φ) fun i => by
      change b.constr ℝ _ (rationalToRealPair (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => real_pair_induction (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, apply_rat_functional_smul_cast, apply_rat_functional_smul_cast, map_smul]

end

structure PeriodComplexStructure2 (Ω : Matrix n n ℂ) (P : RealCoordinatePair n ≃ₗ[ℝ] (n →
    ℂ)) (J : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n)
    (j : (ℝ →ₗ[ℚ] ℚ) → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n) : Prop where
  p : ∀ a, P a = periodMap Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = applyRatFunctional l (J (rationalToRealPair a))
  adj : ∀ a b, symplecticPairing3 (J a) b = symplecticPairing3 (J b) a
  pos : ∀ a ≠ 0, 0 < symplecticPairing3 (J a) a

theorem exists_period_complex_structure2 (h : IsPeriodMatrix Ω) :
    ∃ P J j, PeriodComplexStructure2 Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨J, hFirstCond, hSum8, hCubic⟩ := exists_positive_complex_structure2 h
  rw [← hP] at hFirstCond
  let J' : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n :=
    ⟨⟨J, fun a b => P.injective (by simp only [hFirstCond, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [hFirstCond, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    applyRatFunctional l ∘ₗ J'.restrictScalars ℚ ∘ₗ ratPairToRealLinear, congrFun hP, hFirstCond,
    fun _ _ => rfl, fun a b => (hSum8 a b).2, hCubic⟩

variable {P : RealCoordinatePair n ≃ₗ[ℝ] (n → ℂ)} {J : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n} {j : (ℝ →ₗ[ℚ] ℚ) →
    RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n}
  {P' : RealCoordinatePair n' ≃ₗ[ℝ] (n' → ℂ)} {J' : RealCoordinatePair n' →ₗ[ℝ] RealCoordinatePair n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    RationalCoordinatePair n' →ₗ[ℚ] RationalCoordinatePair n'}

theorem PeriodComplexStructure2.period_compatible_iff_commutes (h : PeriodComplexStructure2 Ω P J j)
    (h' : PeriodComplexStructure2 Ω' P' J' j') {φ : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n'} :
    IsPeriodCompatible Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_real_extension_commuting2 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := real_pair_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := real_pair_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (eq_of_rat_functionals_eq fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end ArithBounds.CoordinateBoundParameters

end

end
