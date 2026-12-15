/- Reading edition
Develops theta products under compatible rational maps, proves invariance under coordinate
reindexing, and combines complex realizations with torsion action and inertia hypotheses.
-/

import P.ExplicitBounds.H.HeightsDiscriminantsAndPrimitiveElements
import P.ExplicitBounds.C.ConjugateThetaFunctionsAndPairings

section

open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : AlgebraicIntermediateField}
  [NumberField M] {E : ℚ → RationalAlgebraicClosure} {θ : RationalCoordinatePair n →
    RationalAlgebraicClosure} {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)}
  {θ' : RationalCoordinatePair n' → RationalAlgebraicClosure} {Φ' : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair n' ⧸ integerLattice2 n')} {e : RationalAlgebraicClosure →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem real_pair_cast_nsmul (k : ℕ) (a : RationalCoordinatePair n) :
    rationalToRealPair (k • a) = (k : ℝ) • rationalToRealPair a := by ext <;> simp [rationalToRealPair]

omit [DecidableEq n'] [Fintype n'] in
theorem exists_continuous_real_extension2 (φ : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n') :
    ∃ T : RealCoordinatePair n →L[ℝ] RealCoordinatePair n', ∀ a, T (rationalToRealPair a) = rationalToRealPair (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => rationalToRealPair (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add).toRatLinearMap.comp φ) fun i => by
      have : rationalToRealPair (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [rationalToRealPair, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (rationalToRealPair (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem theta_translate_double_lattice (h : IsPeriodMatrix Ω) (l : (n → ℤ) × (n → ℤ)) :
    twisted_translate 1 ((2 : ℝ) • integerToRealPair l) (theta7 Ω) = theta7 Ω := by
  have := h.theta_lattice_translation ((2 : ℤ) • l)
  rw [lattice_cast_zsmul, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem half_theta_translate_double_period (h : IsPeriodMatrix Ω) {u l : RationalCoordinatePair n}
    (hu : 2 • u ∈ integerLattice2 n) (hl : l ∈ integerLattice2 n) :
    twisted_translate 1 (rationalToRealPair (2 • l)) (twisted_translate 1 (rationalToRealPair u) (theta7 Ω)) =
      twisted_translate 1 (rationalToRealPair u) (theta7 Ω) := by
  obtain ⟨z, hz⟩ := symplectic_pairing_integral2 hu hl
  obtain ⟨x, hx⟩ := mem_lattice_iff_real_int_pair.1 hl
  have := twisted_translate_comp 1 (rationalToRealPair u) (rationalToRealPair (2 • l)) (theta7 Ω)
  rw [real_pair_cast_nsmul 2 l, hx, Nat.cast_ofNat,
    theta_translate_double_lattice h] at this
  rw [twisted_translate_comp, real_pair_cast_nsmul 2 l, hx, Nat.cast_ofNat, this,
    add_comm, symplectic_skew (rationalToRealPair u)]
  congr 1
  refine exp_pi_i_eq_of_add_two_int z ?_
  rw [← hx, symplectic_smul_left, symplectic_skew, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← symplectic_real_pair_cast, real_pair_cast_nsmul, symplectic_smul_left]
  push_cast
  ring

theorem exists_periodic_theta_pullback_prod (h : PeriodCompatiblePairingFamily Ω Ω' φ N) (hPeriod12 : IsPeriodMatrix Ω)
    (hPeriodLower : IsPeriodMatrix Ω') : ∃ T : ι → RealCoordinatePair n → RealCoordinatePair n',
    (∀ i a, T i (rationalToRealPair a) = rationalToRealPair (φ i a)) ∧ ∀ u : ι → RationalCoordinatePair n',
      (∀ i, 2 • u i ∈ integerLattice2 n') →
      IsThetaForm Ω 1 (fun a => ∏ i, twisted_translate 1 (rationalToRealPair (u i)) (theta7 Ω')
        (T i a)) ∧ ∀ l, twisted_translate 1 (((2 * N : ℕ) : ℝ) • integerToRealPair l)
        (fun a => ∏ i, twisted_translate 1 (rationalToRealPair (u i)) (theta7 Ω') (T i a)) = fun a => ∏ i,
          twisted_translate 1 (rationalToRealPair (u i)) (theta7 Ω') (T i a) := by
  choose T hT using fun i => exists_continuous_real_extension2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, symplecticPairing3 (T i x) (T i y) = symplecticPairing3 x y :=
    fun x y => denseRange_real_pair_cast.induction_on₂
    (p := fun x y => ∑ i, symplecticPairing3 (T i x) (T i y) = symplecticPairing3 x y)
    (isClosed_eq (by unfold symplecticPairing3; fun_prop) (by
      unfold symplecticPairing3; fun_prop)) (fun a b => by
      simp only [hT, symplectic_real_pair_cast]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨IsThetaForm.abelianProd hPeriod12 (l := fun _ => 1) (fun _ =>
    hPeriodLower)
    (fun _ => hPeriodLower.theta_is_theta_form.twisted_translate hPeriodLower _) (fun i =>
      (T i).toLinearMap) A (fun i x => denseRange_real_pair_cast.induction_on
      (p := fun x => periodMap Ω' (T i x) = A i *ᵥ periodMap Ω x) x
      (isClosed_eq (by unfold periodMap complexifyVector; fun_prop) (by
        unfold periodMap complexifyVector; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
  have hWidthBound := mem_lattice_iff_real_int_pair.2 ⟨l, hw⟩
  rw [twisted_translate, ← s, ← hw, ← real_pair_cast_nsmul, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, expPiI (∑ i, f i) = ∏ i, expPiI (f i) from fun f => by
      rw [expPiI, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (half_theta_translate_double_period hPeriodLower (hu i) (h.den i w hWidthBound)) _

noncomputable def algebraicThetaTranslate2 (E : ℚ → RationalAlgebraicClosure) (θ : RationalCoordinatePair n →
    RationalAlgebraicClosure) (b a : RationalCoordinatePair n) : RationalAlgebraicClosure := E (rationalSymplecticPairing b a) * θ (a + b)

omit [DecidableEq n] in
theorem theta_translate_eq_algebraic2 (k : ComplexThetaRealization e Ω c E θ) (b a : RationalCoordinatePair n) :
    twisted_translate 1 (rationalToRealPair b) (theta7 Ω) (rationalToRealPair a) = c * e
      (algebraicThetaTranslate2 E θ b a) := by
  rw [twisted_translate, ← real_pair_cast_add, k.hFourier, algebraicThetaTranslate2, map_mul, k.ex,
    symplectic_real_pair_cast, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem theta_two_half_eq_algebraic_translate (k : ComplexThetaRealization e Ω c E θ) (a : RationalCoordinatePair n)
    (b : BoundedCoordinatePair n 2) :
    thetaCoordinates 2 Ω (rationalToRealPair ((2 : ℚ)⁻¹ • a)) b = c * e (algebraicThetaTranslate2 E θ
      (boundedToRationalPair b) a) := by
  rw [thetaCoordinates, ← real_pair_cast_nsmul, ← real_cast_torsion_representative,
    theta_translate_eq_algebraic2 k, two_nsmul, ← add_smul]
  norm_num

theorem exists_nonzero_half_theta_translate (k : ComplexThetaRealization e Ω c E θ) (a : RationalCoordinatePair n) :
    ∃ b : BoundedCoordinatePair n 2, c * e (algebraicThetaTranslate2 E θ (boundedToRationalPair b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.theta_coordinates_ne_zero even_two two_ne_zero _)).imp fun b h =>
    theta_two_half_eq_algebraic_translate k a b ▸ h

theorem PeriodCompatiblePairingFamily.exists_theta_pullback_sum (h : PeriodCompatiblePairingFamily Ω Ω' φ N) (hPeriod12 : IsPeriodMatrix Ω)
    (k' : ComplexThetaRealization e Ω' c' E θ') :
    ∃ (y : RationalCoordinatePair n) (u : RationalCoordinatePair n') (d : ℂ), (2 * N) • y ∈ integerLattice2 n ∧
      2 • u ∈ integerLattice2 n' ∧
      ∀ a, theta7 Ω (rationalToRealPair a) = d * e (∑ b : BoundedCoordinatePair n (2 * N),
        let x := (2 * N) • boundedToRationalPair b
        E (x.1 ⬝ᵥ x.2 + rationalSymplecticPairing x a + rationalSymplecticPairing y (a + x)) *
          ∏ i, E (rationalSymplecticPairing u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := exists_periodic_theta_pullback_prod h hPeriod12 k'.sg
  obtain ⟨β, hβ⟩ := exists_nonzero_half_theta_translate k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => boundedToRationalPair β) fun i => nsmul_bounded_pair_mem_lattice two_ne_zero _
  have v : ∀ a, ∏ i, twisted_translate 1 (rationalToRealPair (boundedToRationalPair β)) (theta7 Ω')
    (T i (rationalToRealPair a)) =
      c' ^ Fintype.card ι * e (∏ i, algebraicThetaTranslate2 E θ' (boundedToRationalPair β) (φ i a)) :=
        fun a => by
    simp only [t1, theta_translate_eq_algebraic2 k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, twisted_translate 1 (rationalToRealPair (boundedToRationalPair β)) (theta7 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (rationalToRealPair a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using torsion_fourier_sum_eq_smul_theta hPeriod12 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (sum_torsion_fourier_sum (m := 2 * N) (F := F)) (rationalToRealPair 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-boundedToRationalPair b, boundedToRationalPair β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (nsmul_bounded_pair_mem_lattice N2
      b), nsmul_bounded_pair_mem_lattice two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (rationalToRealPair (a - boundedToRationalPair b))
  rw [Pi.smul_apply, twisted_translate, ← real_cast_torsion_representative, ← real_pair_cast_add,
    sub_add_cancel, symplectic_real_pair_cast, smul_eq_mul, torsionFourierSum,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (exp_pi_i_ne_zero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : integerToRealPair (integerRepresentatives x) = rationalToRealPair ((2 * N) • boundedToRationalPair x) := by
    rw [real_pair_cast_nsmul, real_cast_torsion_representative,
      torsion_point_eq_inv_smul_lattice, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((integerRepresentatives x).1 ⬝ᵥ (integerRepresentatives x).2 : ℤ) : ℂ) =
      (((2 * N) • boundedToRationalPair x).1 ⬝ᵥ ((2 * N) • boundedToRationalPair x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • boundedToRationalPair x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [integerRepresentatives, dotProduct]
  simp only [Pi.smul_apply, signedLatticeTranslate, twisted_translate, smul_eq_mul, e₁, e₂,
    ← real_cast_torsion_representative, ← real_pair_cast_add, symplectic_real_pair_cast, v]
  generalize (2 * N) • boundedToRationalPair x = w, boundedToRationalPair b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← exp_pi_i_add, ← exp_pi_i_add, mul_left_comm (c' ^ _), ← mul_assoc (expPiI _) (expPiI _),
      ← exp_pi_i_add]
  congr 2
  simp only [rationalSymplecticPairing, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end ArithBounds.CoordinateBoundParameters

end

section

open ArithBounds.Embedding6 ArithBounds.NumberFieldHeights3
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ArithBounds.CoordinateBoundParameters

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgebraicIntermediateField} [NumberField M] {e : QBar →+* ℂ} {ε : ℚ →
    QBar}
section
variable (q : n ≃ n')

def reindexRealPair (a : RealCoordinatePair n') : RealCoordinatePair n := (a.1 ∘ q, a.2 ∘ q)

def reindexRatPair : RationalCoordinatePair n' →ₗ[ℚ] RationalCoordinatePair n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_real_pair_symm (a : RealCoordinatePair n) : reindexRealPair q (reindexRealPair q.symm a) = a := by
  ext <;> simp [reindexRealPair]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_rat_pair_symm (a : RationalCoordinatePair n) :
    reindexRatPair q (reindexRatPair q.symm a) = a := by ext <;> simp [reindexRatPair]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_rat_pair_mem_lattice {a : RationalCoordinatePair n'} (h : a ∈ integerLattice2 n') :
    reindexRatPair q a ∈ integerLattice2 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem symplectic_reindex_real_pair (a b : RealCoordinatePair n') :
    symplecticPairing3 (reindexRealPair q a) (reindexRealPair q b) = symplecticPairing3 a b := by
  simp only [symplecticPairing3, reindexRealPair, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem symplectic_reindex_rat_pair (a b : RationalCoordinatePair n') :
    rationalSymplecticPairing (reindexRatPair q a) (reindexRatPair q b) = rationalSymplecticPairing a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_equiv_mulVec_comp (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem period_map_reindex2 (Ω : Matrix n' n' ℂ) (a : RealCoordinatePair n') :
    periodMap (Ω.submatrix q q) (reindexRealPair q a) = periodMap Ω a ∘ q :=
  congrArg (· + complexifyVector a.2 ∘ q) (submatrix_equiv_mulVec_comp q Ω (complexifyVector a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem period_dot_product_reindex (Ω : Matrix n' n' ℂ) (a : RealCoordinatePair n') :
    complexifyVector (reindexRealPair q a).1 ⬝ᵥ periodMap (Ω.submatrix q q)
      (reindexRealPair q a) = complexifyVector a.1 ⬝ᵥ periodMap Ω a := by
  rw [period_map_reindex2]
  exact comp_equiv_dotProduct_comp_equiv (complexifyVector a.1) (periodMap Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem theta_reindex (Ω : Matrix n' n' ℂ) (a : RealCoordinatePair n') :
    theta7 (Ω.submatrix q q) (reindexRealPair q a) = theta7 Ω a := by
  rw [theta7, theta7, period_dot_product_reindex, period_map_reindex2]
  congr 1
  unfold thetaSeries3
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg expPiI ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (periodMap Ω a ∘ q)) (submatrix_equiv_mulVec_comp q Ω fun i => (l i : ℂ))

theorem siegel_reindex2 (h : IsPeriodMatrix Ω') : IsPeriodMatrix (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem signed_theta_section_reindex {F : RealCoordinatePair n' →
    ℂ} (h : IsSignedThetaSection Ω' (integerLattice2 n') F) :
    IsSignedThetaSection (Ω'.submatrix q q) (integerLattice2 n) fun a => F (reindexRealPair q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = reindexRealPair q x := ⟨_, (reindex_real_pair_symm q a).symm⟩
    have := reindex_real_pair_symm q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, period_dot_product_reindex, f2]
    rw [period_map_reindex2]
    congr 2
    funext i
    simp
  · refine (s _ (reindex_rat_pair_mem_lattice q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (reindexRealPair q.symm a)
    simp only [twisted_translate, Pi.smul_apply] at this ⊢
    rw [← this, ← symplectic_reindex_real_pair q.symm]
    rfl

end

theorem exists_conjugate_theta_realization (h : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, IsPeriodMatrix Ω' ∧ IsSignedThetaSection Ω' (integerLattice2 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n, (∀ l ∈ integerLattice2 n, U l ∈ integerLattice2 n) ∧ ∀ a,
      N • a ∈ integerLattice2 n →
      σ (theta7 Ω (rationalToRealPair a)) = F (rationalToRealPair (U a)) ∧
        ∀ b, N • b ∈ integerLattice2 n →
          σ (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    Torsion7.exists_rational_conjugate_theta_lifts (siegel_reindex2 q.symm h) σ
  refine ⟨_, _, siegel_reindex2 q s, signed_theta_section_reindex q f, fun N hN => ?_⟩
  obtain ⟨U, u1, hLeMul3⟩ := k N hN
  have m : ∀ a, N • a ∈ integerLattice2 n → N • reindexRatPair q.symm a ∈ integerLattice2 _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact reindex_rat_pair_mem_lattice _ ha
  refine ⟨reindexRatPair q ∘ₗ U ∘ₗ reindexRatPair q.symm, fun l hl =>
    reindex_rat_pair_mem_lattice _ (u1 _ (reindex_rat_pair_mem_lattice _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← theta_reindex q.symm]
    refine (hLeMul3 _ (m a ha)).1.trans (congrArg F ?_)
    exact (reindex_real_pair_symm q.symm _).symm
  · rw [← symplectic_reindex_rat_pair q.symm, (hLeMul3 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, symplectic_reindex_rat_pair]

theorem theta_model_of_action_and_inertia {c : ℂ} {θ : RationalCoordinatePair n →
    QBar} {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)}
    (h : ComplexThetaRealization e Ω c ε θ) (k : ContinuousThetaAction ε θ Φ)
    (u : ∃ m, ∀ g : absoluteFixingGroup M, IsInertiaAboveBound m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    ArithmeticThetaData ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (exists_nonzero_half_theta_translate h 0).choose_spec
  refine ⟨fun r hr => RationalThetaLaws.map_of_injective_and_smul e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.hFourier] using theta_satisfies_addition_law h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable QBar := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ QBar := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ QBar).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_countable_field e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, hCombined3⟩ := exists_conjugate_theta_realization h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [twisted_translate, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (hCombined3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.hFourier, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ArithBounds.CoordinateBoundParameters

end

end
