/- Reading edition
Shows that proportional theta data yield a complex matrix relating the period matrices
through an integral matrix preserving the standard symplectic form.
-/

import P.Periods.P.PolarizationBoundsAndLevelExtension
import P.Periods.T.ThetaNullRigidityAndPeriodFiniteness

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem exponent_cocycle_symm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V →
    ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a,
      c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a),
        div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by
      fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

theorem continuous_of_eq_smul {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) :
      Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

private theorem pairing_eq_of_proportional_theta {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}
    (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (S : RealCoordinatePair (Fin g) →L[ℝ] RealCoordinatePair
    (Fin g))
    (hS : ∀ l, ∃ u, S (integerToRealPair l) = integerToRealPair u) (k : ∀ a, ∃ c : ℂ,
      thetaCoordinates 2 Ω a = c • thetaCoordinates 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
      symplecticPairing3 (S (integerToRealPair l)) (S (integerToRealPair l')) = symplecticPairing3 (integerToRealPair l)
      (integerToRealPair l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, IsPeriodMatrix W →
    Continuous (thetaCoordinates 2 W) := fun hW =>
    continuous_pi fun b => (IsThetaForm.twisted_translate hW hW.theta_is_theta_form
      (boundedToRealPair b)).continuous2.comp (continuous_const_smul _)
  have ne := h'.theta_coordinates_ne_zero even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.theta_coordinates_ne_zero even_two two_ne_zero a (by
    rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → RealCoordinatePair (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * symplecticPairing3 a (integerToRealPair l) -
      (2 : ℕ) ^ 2 * symplecticPairing3 (S a) (S (integerToRealPair l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, symplecticPairing3]
    fun_prop
  have mult : ∀ l a, c (a + integerToRealPair l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + integerToRealPair l)
    rw [map_add, hu, h.theta_coords_add_lattice_of_even even_two,
      h'.theta_coords_add_lattice_of_even even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := exponent_cocycle_symm (continuous_of_eq_smul (cont h) ((cont h').comp S.continuous) (fun a =>
    ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : RealCoordinatePair (Fin g), symplecticPairing3 0 a = 0 := fun a => by simp [symplecticPairing3]
  simp only [β, map_zero, zero, symplectic_pairing_swap (integerToRealPair l) (integerToRealPair l'),
    symplectic_pairing_swap (S (integerToRealPair l)) (S (integerToRealPair l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

private theorem periodMatrix_mulVec_intCast (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    periodMatrix Ω *ᵥ (fun i => (v i : ℂ)) = periodMap Ω (integerToRealPair (v ∘ Sum.inl,
      v ∘ Sum.inr)) := by
  funext i
  simp [periodMap, integerToRealPair, complexifyVector, mulVec, dotProduct, one_apply]

private theorem lattice_pairing_eq_neg_dotProduct_J (v w : Fin g ⊕ Fin g → ℤ) :
    symplecticPairing3 (integerToRealPair (v ∘ Sum.inl, v ∘ Sum.inr)) (integerToRealPair (w ∘ Sum.inl,
      w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [symplectic_pairing_integer_pairs, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

theorem exists_symplectic_of_theta_proportional {M : ℕ} {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L)
    (M₀ : M ≠ 0)
    (hM : twiceFactorialPeriodBound g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω') {c : ℂ}
    (k : thetaNullValue M z.Ω = c • thetaNullValue M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * periodMatrix z.Ω = periodMatrix Ω' * U.map ((↑) : ℤ → ℂ) ∧
        Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, hWitness⟩ := exists_linear_equiv_matching_theta z M₀ hM h k
  obtain ⟨P, hP⟩ := z.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨P', hP'⟩ := h.exists_period_map_equiv
  let S : RealCoordinatePair (Fin g) →L[ℝ] RealCoordinatePair (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, periodMap Ω' (S a) = T (periodMap z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (integerToRealPair (v ∘ Sum.inl, v ∘ Sum.inr)) = integerToRealPair (u ∘ Sum.inl, u ∘ Sum.inr) :=
        fun v => by
    obtain ⟨u, hu⟩ := (hT (periodMatrix z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← periodMatrix_mulVec_intCast, ← periodMatrix_mulVec_intCast]
    exact hu.symm
  have form := pairing_eq_of_proportional_theta z.isPeriodMatrix h S (fun l =>
    (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := hWitness (periodMap z.Ω a)
    rw [z.isPeriodMatrix.theta_coords_eq_phase_smul,
      h.theta_coords_eq_phase_smul, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (exp_pi_i_ne_zero _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (integerToRealPair (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← periodMatrix_mulVec_intCast, ← periodMatrix_mulVec_intCast, ← LinearEquiv.coe_coe,
      ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl,
      Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, lattice_pairing_eq_neg_dotProduct_J, lattice_pairing_eq_neg_dotProduct_J, Int.cast_inj, neg_inj,
      mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end Reduction24
