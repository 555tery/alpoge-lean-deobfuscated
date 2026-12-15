/- Reading edition
Derives polynomial addition laws from theta identities and torsion nonvanishing, then
establishes the level-four addition law and a complex theta parametrization with the
prescribed lattice.
-/

import P.ExplicitBounds.L.LatticeThetaFormsAndAdditionLaws
import P.ExplicitBounds.P.ProjectiveCoordinatesAndThetaProducts
import P.ExplicitBounds.T.ThetaTranslateNormComparison
import P.ExplicitBounds.T.ThetaProductReflectionIdentities

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem addition_law_of_theta_identities {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RationalCoordinatePair (Fin g) →
    k} (h : RationalThetaLaws r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : hasNonvanishingTorsionShift r θ) :
      HasAdditionLaw r (rationalThetaCoordinates (r ^ 2) e θ) := by
  have hRNeZero : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hRNeZero
  have hValEqOne : ∀ a (b : BoundedCoordinatePair (Fin g) (r ^ 2)), rationalThetaCoordinates (r ^ 2) e θ a b = shiftedTheta e θ
    (r ^ 2 • a) (boundedToRationalPair b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have hDvdNeg : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have hFailure : ∀ b : BoundedCoordinatePair (Fin g) (r ^ 2),
    -boundedToRationalPair (-b) - boundedToRationalPair b ∈ integerLattice2 (Fin g) := fun b => by
    choose f hf using hDvdNeg
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_lattice_iff_integer_image.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => shifted_theta_proportional_mod_lattice h (hFailure b)
  have infinitePlace_natCast2 : ∀ a (b : BoundedCoordinatePair (Fin g) (r ^ 2)),
    shiftedTheta e θ (-(r ^ 2 • a)) (boundedToRationalPair b) =
      u (-b) * rationalThetaCoordinates (r ^ 2) e θ a (-b) := fun a b => by
    rw [hValEqOne, ← hu, neg_neg, ← shifted_theta_neg_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have project2 : ∀ B : RationalCoordinatePair (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, hBase75, hNormSub3⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_lattice_iff_integer_image.1 (sq_smul_mem_lattice hBase75)
    obtain ⟨i, h1, -⟩ := exists_lattice_rep_with_remainders m0 hz
    obtain ⟨v, -, hWitness⟩ := shifted_theta_proportional_mod_lattice h h1
    have := hWitness (r ^ 2 • a)
    rw [← hValEqOne, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (character_ne_zero h _) hNormSub3 this
  · obtain ⟨b, hBase75, hNormSub3⟩ :=
      hs (boundedToRationalPair i - boundedToRationalPair j + ∑ s, boundedToRationalPair (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → RationalCoordinatePair (Fin g) :=
      Function.update (fun _ => c) o (boundedToRationalPair i - boundedToRationalPair j + ∑ s,
      boundedToRationalPair (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using hNormSub3
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := exists_shifted_theta_prod_expansion h hRNeZero h₀ cd
      (Sum.elim (fun _ => boundedToRationalPair j) (Sum.elim (fun _ =>
        -boundedToRationalPair i) (Sum.elim γ fun s => -boundedToRationalPair (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact nsmul_bounded_pair_mem_lattice m0 j
        · exact smul_neg (r ^ 2) (boundedToRationalPair i) ▸ neg_mem
            (nsmul_bounded_pair_mem_lattice m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (nsmul_bounded_pair_mem_lattice m0 i)
              (nsmul_bounded_pair_mem_lattice m0 j))
              (sum_mem fun s _ => nsmul_bounded_pair_mem_lattice m0 _))
                (sq_smul_mem_lattice hBase75)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sq_smul_mem_lattice c1
        · exact smul_neg (r ^ 2) (boundedToRationalPair (l s)) ▸ neg_mem
            (nsmul_bounded_pair_mem_lattice m0 _))
      (by
        convert add_mem hBase75 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (boundedToRationalPair (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, project2]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        shifted_theta_neg_neg h,
        Pi.zero_apply, shifted_theta_zero h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, infinitePlace_natCast2, ← hValEqOne] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem rational_theta_coordinates_eq (m : ℕ) (a : RationalCoordinatePair (Fin g)) :
    rationalThetaCoordinates m (fun t => expPiI t) (fun a =>
      theta7 Ω (rationalToRealPair a)) a = thetaCoordinates m Ω (rationalToRealPair a) := by
  funext b
  simp only [rationalThetaCoordinates, thetaCoordinates, twisted_translate]
  congr 2
  · simp [rationalSymplecticPairing, symplecticPairing3, boundedToRationalPair, boundedToRealPair, rationalToRealPair,
      dotProduct]
  · ext <;> simp [rationalToRealPair, boundedToRationalPair, boundedToRealPair]

theorem mem_standard_lattice_iff_int_pair {a : RealCoordinatePair (Fin g)} :
    a ∈ standardLattice g ↔ ∃ l, a = integerToRealPair l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, lattice_cast_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (lattice_cast_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [integerToRealPair]⟩

private theorem eq_mod_lattice_of_theta_smul (h : IsPeriodMatrix Ω)
    {a a' : RealCoordinatePair (Fin g)} {c : ℂ} (k : thetaCoordinates 4 Ω a = c • thetaCoordinates 4 Ω a') :
    ∃ l, a = a' + integerToRealPair l := by
  have k₁ : ∀ x, twisted_translate 1 ((4 : ℝ)⁻¹ • integerToRealPair x) (theta7 Ω) ((4 : ℝ) • a) =
      c * twisted_translate 1 ((4 : ℝ)⁻¹ • integerToRealPair x) (theta7 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := exists_residue_translation (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := twisted_translate_comp 1 (boundedToRealPair r) (integerToRealPair l) (theta7 Ω)
    rw [h.theta_lattice_translation, twisted_translate_smul,
      show boundedToRealPair r + integerToRealPair l = (4 : ℝ)⁻¹ • integerToRealPair x by
      rw [hl, lattice_cast_add, lattice_cast_zsmul, smul_add, Int.cast_natCast,
        torsion_point_eq_inv_smul_lattice]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have e3 : twisted_translate 1 (boundedToRealPair r) (theta7 Ω)
      ((4 : ℝ) • a) = c * twisted_translate 1 (boundedToRealPair r) (theta7 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (exp_pi_i_ne_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, e3, mul_left_comm]
  have k₂ : ∀ x a i, thetaCoordinates 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • integerToRealPair x) i =
      expPiI (symplecticPairing3 (boundedToRealPair i) ((4 : ℝ)⁻¹ • integerToRealPair x) : ℝ) * expPiI
        (-symplecticPairing3 (integerToRealPair x) a : ℝ) *
        twisted_translate 1 ((4 : ℝ)⁻¹ • integerToRealPair (x + (2 : ℤ) • integerRepresentatives i)) (theta7 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [thetaCoordinates, twisted_translate, twisted_translate, torsion_point_eq_inv_smul_lattice,
      lattice_cast_add, lattice_cast_zsmul, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add]
    congr 2
    · simp only [smul_add, smul_smul, symplectic_add_left, symplectic_add_right,
        symplectic_smul_left, symplectic_smul_right]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, expPiI (symplecticPairing3 (integerToRealPair x) a : ℝ) • thetaCoordinates 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • integerToRealPair x) =
      (c * expPiI (symplecticPairing3 (integerToRealPair x) a' : ℝ)) • thetaCoordinates 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • integerToRealPair x) := fun x => by
    have z : ∀ t : ℝ, expPiI t * expPiI (-t : ℝ) = 1 :=
      fun t => by rw [← exp_pi_i_add]; simp [exp_pi_i_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (expPiI (symplecticPairing3 (boundedToRealPair i)
      ((4 : ℝ)⁻¹ • integerToRealPair x) : ℝ) * c *
      twisted_translate 1 ((4 : ℝ)⁻¹ • integerToRealPair (x + (2 : ℤ) • integerRepresentatives i)) (theta7 Ω)
        ((4 : ℝ) • a')) *
        (z (symplecticPairing3 (integerToRealPair x) a) - z (symplecticPairing3 (integerToRealPair x) a'))
  obtain ⟨l, hl⟩ :=
    h.lattice_congruent_of_theta_two_smul ((eq_inv_smul_iff₀ (exp_pi_i_ne_zero _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [lattice_cast_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • integerToRealPair l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, expPiI (symplecticPairing3 (integerToRealPair x) a' : ℝ) * expPiI (8 * symplecticPairing3 a'
    (integerToRealPair l) : ℝ) *
      expPiI (symplecticPairing3 (integerToRealPair x) (integerToRealPair l) : ℝ) = c * expPiI
        (symplecticPairing3 (integerToRealPair x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.theta_coords_add_lattice_of_even even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.theta_coordinates_ne_zero even_two two_ne_zero _) this)
    simp only [← exp_pi_i_add, symplectic_add_left, symplectic_add_right,
      symplectic_smul_left, symplectic_smul_right]
    congr 1
    push_cast
    ring
  have hEven : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [lattice_cast_zero, show ∀ y : RealCoordinatePair (Fin g), symplecticPairing3 0 y = 0 by
      simp [symplecticPairing3], Complex.ofReal_zero, exp_pi_i_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (expPiI _),
      mul_eq_left₀ (mul_ne_zero (exp_pi_i_ne_zero _) (exp_pi_i_ne_zero _))] at e1
    obtain ⟨z, hz⟩ :=
      is_integer_of_exp_two_pi_i_eq_one (r := symplecticPairing3 (integerToRealPair x)
      (integerToRealPair l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [symplectic_lattice_pair, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hEven (0, -Pi.single i 1)
  choose q hq using fun i => hEven (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [integerToRealPair, hp, hq]

end

theorem theta_four_addition_law (h : IsPeriodMatrix Ω) :
    HasAdditionLaw 2 (thetaCoordinates 4 Ω) := by
  refine ⟨h.theta_coordinates_ne_zero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (addition_law_of_theta_identities (theta_satisfies_addition_law h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.theta_coordinates_ne_zero even_two two_ne_zero (rationalToRealPair ((2 : ℚ)⁻¹ • a)))
    rw [← rational_theta_coordinates_eq, rationalThetaCoordinates, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, nsmul_bounded_pair_mem_lattice two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => thetaCoordinates 4 Ω a b := fun b =>
    (h.theta_is_theta_form.twisted_translate h _).continuous2.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_torsion_pairs.prod dense_torsion_pairs).induction
    (P := fun x : RealCoordinatePair _ × RealCoordinatePair _ =>
    MvPolynomial.eval (Sum.elim (thetaCoordinates 4 Ω x.1) (thetaCoordinates 4 Ω x.2)) P =
      thetaCoordinates 4 Ω (x.1 + x.2) i * thetaCoordinates 4 Ω (x.1 - x.2) i' * ∏ t,
        thetaCoordinates 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := exists_rational_pair_of_torsion hx
    obtain ⟨y, rfl⟩ := exists_rational_pair_of_torsion hy
    have := p2 x y
    simp only [rational_theta_coordinates_eq] at this
    rwa [show rationalToRealPair (x + y) = rationalToRealPair x + rationalToRealPair y by ext <;> simp [rationalToRealPair],
      show rationalToRealPair (x - y) = rationalToRealPair x - rationalToRealPair y by
        ext <;> simp [rationalToRealPair]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_theta_parametrization (h : IsPeriodMatrix Ω) :
    ∃ Λ, (∀ a, periodMap Ω a ∈ Λ ↔ a ∈ standardLattice g) ∧
    ThetaParametrization (RingHom.id ℂ) Λ (holomorphicThetaCoordinates 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨K, k1_2, k2⟩ := exists_compact_lattice_representatives (n := Fin g)
  have logDetDefect : ∀ m, Differentiable ℂ (holomorphicThetaCoordinates m Ω) := fun m => differentiableOn_univ.1
    (analytic_theta_coordinates (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (standardLattice g).map (P : RealCoordinatePair (Fin g) →+ Fin g → ℂ) ↔
    a ∈ standardLattice g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : RealCoordinatePair (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, logDetDefect 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, k1_2.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, theta_coords_eq_phase_smul_translates h]
    exact smul_ne_zero (inv_ne_zero (exp_pi_i_ne_zero _)) (h.theta_coordinates_ne_zero (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_standard_lattice_iff_int_pair, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := eq_mod_lattice_of_theta_smul h (a := a) (a' := b) (by
        rw [h.theta_coords_eq_phase_smul, k, theta_coords_eq_phase_smul_translates h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, theta_coords_eq_phase_smul_translates h,
        h.theta_coords_add_lattice_of_even   (by
          decide), h.theta_coords_eq_phase_smul, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, boundedToRealPair (D b) = boundedToRealPair b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, holomorphicThetaCoordinates 2 Ω ((2 : ℂ) • z) = fun b =>
      holomorphicThetaCoordinates 4 Ω z (D b) := fun z => funext fun b => by
      simp only [holomorphicThetaCoordinates, e1, smul_smul]
      norm_num
    have d1 := ((logDetDefect 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (logDetDefect 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => holomorphicThetaCoordinates 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_theta_two_deriv_smul (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := k2 a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact mem_standard_lattice_iff_int_pair.2 ⟨l, rfl⟩⟩

end ArithBounds.ThetaUniformization

end

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

theorem theta_coordinates_addition_law {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : RationalCoordinatePair (Fin g) → k} (h : RationalThetaLaws r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : hasNonvanishingTorsionShift r θ) :
      HasAdditionLaw r (rationalThetaCoordinates (r ^ 2) E θ) := addition_law_of_theta_identities h hr h₀ hs

end ArithBounds.ThetaUniformization

end
