/- Reading edition
Develops first-jet matrices and maximal minors of theta-type sections, shows how they
scale under multiplication and shears, and deduces that proportional theta vectors differ
by a lattice point.
-/

import P.Periods.C.ConjugateThetaSectionsAndTraces
import P.Periods.T.ThetaNullRigidityAndPeriodFiniteness

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : GaloisThetaSystem g k ⊤} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {E : RealCoordinatePair (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiableAt_line_of_isThetaForm {t : ℝ} (h : IsThetaForm Ω t E)
    (a v : RealCoordinatePair (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      expPiI (t * ((complexifyVector a.1 + s • complexifyVector v.1) ⬝ᵥ
        (periodMap Ω a + s • periodMap Ω v))) * f (periodMap Ω a + s • periodMap Ω v) :=
    (differentiable_exp_pi_i.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, period_map_add, period_map_smul, Prod.fst_add, Prod.smul_fst, complexify_vector_add,
    complexify_vector_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem maximal_minors_column_shear_scale {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    rowMinor T' = (α * β ^ g) • rowMinor T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [rowMinor, e₁, det_mul_row, e₂, det_mul_row]
  simp [rowMinor, mul_assoc]

theorem sum_pderiv_mul_firstJet_eq_zero [Fintype ι] (h : ∀ l, IsThetaForm Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * jetMatrix2 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [jetMatrix2, zero, mul_comm] using e
  · have e := hasDerivAt_eval_comp (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiableAt_line_of_isThetaForm (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem firstJetMatrix_weighted_sum {α : Type} [Fintype α] {φ : α → ι → RealCoordinatePair (Fin g) → ℂ} (h : ∀ u l,
    IsThetaForm Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : jetMatrix2 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * jetMatrix2 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiableAt_line_of_isThetaForm (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem alternating_sum_firstJet_mul (h : ∀ l, IsThetaForm Ω q (ψ l))
    (hE : IsThetaForm Ω q' E) (a) :
    rowMinor (jetMatrix2 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • rowMinor (jetMatrix2 ψ a) := by
  rw [pow_succ']
  refine maximal_minors_column_shear_scale (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiableAt_line_of_isThetaForm (h l) a _).hasDerivAt.fun_mul
    (differentiableAt_line_of_isThetaForm hE a _).hasDerivAt).deriv.trans ?_
  simp only [jetMatrix2, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem hasDerivAt_thetaCoordinate_translate (h : IsPeriodMatrix Ω) (a : RealCoordinatePair (Fin g)) (i : Fin g)
    (b : BoundedCoordinatePair (Fin g) N) :
    HasDerivAt (fun s : ℝ => thetaCoordinate2 N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * thetaJetMatrix N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * thetaJetMatrix N Ω a b none) 0 := by
  have d := (has_deriv_at_exp_pi_i_comp (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (symplecticPairing3 (boundedToRealPair b) a : ℂ))).fun_mul
    (hasDerivAt_thetaSeries_jets h (a + boundedToRealPair b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : complexifyVector (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexifyVector, Pi.single_apply]
      split_ifs <;> simp
    simp only [thetaCoordinate2, thetaJetMatrix, of_apply, jets2, Option.elim, one_mul, ← tsum_mul_left,
      ← exp_pi_i_add]
    refine tsum_congr fun l => congrArg expPiI ?_
    simp only [symplecticPairing3, Prod.fst_add, Prod.snd_add, add_zero, complexify_vector_add, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [thetaJetMatrix, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [jets2, jets2]
    simp only [Option.elim, one_mul]
    ring

theorem firstJet_scaled_eq_smul_tangent (h : IsPeriodMatrix Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    rowMinor (jetMatrix2 (fun b x => thetaCoordinate2 N Ω ((N : ℝ) • x) b) a) = c • jetMinor N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    maximal_minors_column_shear_scale (T := thetaJetMatrix N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using hasDerivAt_thetaCoordinate_translate h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [jetMatrix2, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem exists_char_lift_of_even (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) N, ∀ b,
    boundedToRealPair (e b) = boundedToRealPair b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [boundedToRealPair, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem even_level_theta_tangent_nonzero (N₀ : N ≠ 0) (hN : Even N) : JetMinorsNonvanishing g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := exists_char_lift_of_even (g := g) N₀ hN
  refine level_two_tangent_criterion g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [thetaJetMatrix, submatrix_apply, of_apply, Function.comp_apply, he]

theorem eq_add_lattice_of_theta_proportional (h : IsPeriodMatrix Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : RealCoordinatePair (Fin g)} {c : ℂ}
    (e : thetaCoordinate2 N Ω a = c • thetaCoordinate2 N Ω a') : ∃ l, a = a' + integerToRealPair l := by
  obtain ⟨f, hf⟩ := exists_char_lift_of_even (g := g) N₀ hN
  have key (x : RealCoordinatePair (Fin g)) (b) :
    thetaCoordinates 2 Ω ((2 : ℝ)⁻¹ • x) b = thetaCoordinate2 N Ω x (f b) := by
    rw [theta_coord_eq_translate h, hf, thetaCoordinates, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.lattice_congruent_of_theta_two_smul (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [lattice_cast_zsmul, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end Reduction24
