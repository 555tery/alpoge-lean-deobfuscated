/- Reading edition
Defines families of period maps whose pulled-back symplectic forms sum to a prescribed
multiple and derives theta product identities and computable height estimates.
-/

import P.Periods.T.ThetaQuarticsAndNormalizedHeights
import P.Periods.P.PolarizationBoundsAndLevelExtension

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h : ℕ}

def HasPolarizedPeriodMaps (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * periodMatrix Ω = periodMatrix W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end Reduction24

end

section

open ArithBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def realLinearOfIntMatrix (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem sum_elim_realPeriodMap (a : RealCoordinatePair (Fin g)) :
    Sum.elim (realLinearOfIntMatrix Φ a).1 (realLinearOfIntMatrix Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem realPeriodMap_preserves_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', realLinearOfIntMatrix Φ (integerToRealPair l) = integerToRealPair l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (sum_elim_realPeriodMap Φ _) (.inl i)).trans (by simp [integerToRealPair, mulVec, dotProduct])
  · exact (congrFun (sum_elim_realPeriodMap Φ _) (.inr i)).trans (by simp [integerToRealPair, mulVec, dotProduct])

private theorem period_eval_realPeriodMap {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * periodMatrix Ω = periodMatrix W * Φ.map ((↑) : ℤ → ℂ))
    (a : RealCoordinatePair (Fin g)) : periodMap W (realLinearOfIntMatrix Φ a) = A *ᵥ periodMap Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : RealCoordinatePair (Fin n)) :
      periodMap X a = periodMatrix X *ᵥ complexifyVector (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, sum_elim_realPeriodMap, ← mulVec_mulVec]
  congr 1
  ext i
  simp [complexifyVector, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem sym_eq_neg_dotProduct_J (a b : RealCoordinatePair (Fin g)) :
    symplecticPairing3 a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [symplecticPairing3, neg_mulVec, sub_eq_neg_add]

private theorem sum_sym_realPeriodMap2 {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : RealCoordinatePair (Fin g)) :
    ∑ i, symplecticPairing3 (realLinearOfIntMatrix (Φ i) a) (realLinearOfIntMatrix (Φ i) b) = k ^ 2 * symplecticPairing3 a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [sym_eq_neg_dotProduct_J, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sym_eq_neg_dotProduct_J, sum_elim_realPeriodMap, sum_elim_realPeriodMap, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem HasPolarizedPeriodMaps.exists_theta_proportional (s : HasPolarizedPeriodMaps Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (hPeriod12 : IsPeriodMatrix Ω) (hW : IsPeriodMatrix W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : BoundedCoordinatePair (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      BoundedCoordinatePair (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * thetaNullValue M Ω b = ∑ d, u d * ∏ i,
        thetaNullValue (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero hW even_two two_ne_zero 0)
  rw [theta_coord_eq_translate hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • realLinearOfIntMatrix (Φ i)
  have form (a b) : ∑ i, 1 * symplecticPairing3 (T i a) (T i b) = 1 * symplecticPairing3 a b := by
    simp only [T, LinearMap.smul_apply, symplectic_smul_left, symplectic_smul_right,
      ← Finset.mul_sum, sum_sym_realPeriodMap2 hΦ]
    field_simp
  have holomorphic := IsThetaForm.abelianProd hPeriod12 (fun _ => hW) (fun _ =>
    hW.theta_is_theta_form.twisted_translate hW (boundedToRealPair β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, period_map_smul, period_eval_realPeriodMap _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using torsion_fourier_sum_eq_smul_theta (m := 2 * k) hPeriod12 (even_two_mul k) holomorphic fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := smul_torsion_point_is_lattice β
    have shift (i) :
      twisted_translate 1 (boundedToRealPair β) (theta7 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • integerToRealPair l)) =
        expPiI (-(1 * symplecticPairing3 (T i (((2 * k : ℕ) : ℝ) • integerToRealPair l)) (T i x) : ℝ)) *
          twisted_translate 1 (boundedToRealPair β) (theta7 W) (T i x) := by
      obtain ⟨l', e⟩ := realPeriodMap_preserves_lattice (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • integerToRealPair l) = integerToRealPair ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, lattice_cast_zsmul]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, translated_theta_add_lattice hW, ← exp_pi_i_int,
        ← exp_pi_i_add, ← exp_pi_i_add, ← symplectic_smul_left,
        show (2 : ℝ) • boundedToRealPair β = integerToRealPair w from hw,
          symplectic_lattice_pair, one_mul]
      congr 1
      refine exp_pi_i_eq_of_add_two_int (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [twisted_translate, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← exp_pi_i_sum, ← mul_assoc, ← exp_pi_i_add,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        exp_pi_i_zero, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sum_torsion_fourier_sum (m := 2 * k) (F := fun a => ∏ i,
      twisted_translate 1 (boundedToRealPair β) (theta7 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : BoundedCoordinatePair (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : BoundedCoordinatePair (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      twisted_translate 1 (boundedToRealPair β) (theta7 W)
        (T i (boundedToRealPair b - boundedToRealPair e + integerToRealPair (integerRepresentatives d))) = u *
        thetaNullValue (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      realPeriodMap_preserves_lattice (Φ i) ((2 * k : ℤ) • integerRepresentatives b + (-M : ℤ) • integerRepresentatives e +
      (2 * M * k : ℤ) • integerRepresentatives d)
    convert exists_linear_combination_of_translate hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [scaledLatticePoint, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, lattice_cast_add,
      lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul, lattice_cast_zsmul,
      torsion_point_eq_inv_smul_lattice, torsion_point_eq_inv_smul_lattice]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : isTorsionPair (boundedToRealPair b - boundedToRealPair e) := by
    simpa [sub_eq_add_neg] using torsion_add (torsion_point_is_torsion b)
      (torsion_int_smul (torsion_point_is_torsion e) (-1))
  refine ⟨_, s, fun d =>
    (is_of_fin_order_ex_int_mul_sym (torsion_point_is_torsion e) rat (-1)).mul
    ((is_of_fin_order_ex_int_mul_sym (torsion_point_is_torsion e)
      (lattice_cast_is_torsion (integerRepresentatives d)) (-2)).mul
      ((is_of_fin_order_ex_rat ((integerRepresentatives d).1 ⬝ᵥ (integerRepresentatives d).2 : ℤ)).mul
      ((is_of_fin_order_ex_int_mul_sym (lattice_cast_is_torsion (integerRepresentatives d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (boundedToRealPair b - boundedToRealPair e)
  simp only [torsionFourierSum, signedLatticeTranslate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    CoordinateBoundParameters.twisted_translate.eq_1 1 (integerToRealPair _),
    CoordinateBoundParameters.twisted_translate.eq_1 1 (boundedToRealPair e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (expPiI _), ← exp_pi_i_add, neg_mul, neg_add_cancel, exp_pi_i_zero,
    one_mul, thetaNullValue]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module Height

theorem thetaNullValues_ne_zero {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    thetaNullValue M Ω ≠ 0 := fun e => thetaCoordinates_ne_zero h hM M₀ 0 (funext fun b => by
  rw [theta_coord_eq_translate h, twisted_translate, zero_add, show theta7 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem logHeight_le_bound2 :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicThetaPoint g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → IsPeriodMatrix W →
      HasAlgebraicThetaNullOfHeight n W → HasPolarizedPeriodMaps z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_theta_proportional k₀ hM z.isPeriodMatrix hW
  obtain ⟨μ, μ₀, hμ⟩ := z.hMatches
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => thetaNullValues_ne_zero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [thetaNull_eight_eq_phase_mul hW, e, q, Pi.zero_apply, mul_zero])
  have kappa := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeight_ratio_bound_of_theta_relations (δ := BoundedCoordinatePair (Fin h) 2) (ε := BoundedCoordinatePair (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • thetaNullValue (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero kappa) (thetaNullValues_ne_zero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := thetaNull_pow_four_eq_sum hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (BoundedCoordinatePair (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end Reduction24

end
