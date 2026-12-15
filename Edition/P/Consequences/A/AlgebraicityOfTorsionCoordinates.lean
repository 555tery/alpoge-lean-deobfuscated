/- Reading edition
Shows prime torsion points of a curve over algebraic numbers have algebraic coordinates,
handling two-torsion directly and odd primes via counting torsion points and descending to
the coefficient number field.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData Polynomial WeierstrassCurve

namespace TorsionAlgebraicity

theorem exists_algebraic_of_integral {S : Type} [Field S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.IsAlgebraic ℚ S] {z : ℂ} (hz : IsIntegral S z) :
    ∃ z' : AlgebraicNumbers2, (z' : ℂ) = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 (hz.trans_isAlgebraic (R := ℚ))⟩, rfl⟩

theorem two_torsion_coords_algebraic (W : WeierstrassCurve AlgebraicNumbers2) (x y : ℂ) (h)
    (h2 : 2 • (.some x y h : (W.map (algebraMap AlgebraicNumbers2 ℂ)).toAffine.Point) = 0) :
    (∃ x' : AlgebraicNumbers2, (x' : ℂ) = x) ∧ ∃ y' : AlgebraicNumbers2, (y' : ℂ) = y := by
  have hneg := eq_neg_of_add_eq_zero_left (by rwa [two_smul] at h2)
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
  have hy : 2 * y + algebraMap AlgebraicNumbers2 ℂ W.a₁ * x + algebraMap AlgebraicNumbers2 ℂ W.a₃ = 0 := by
    have := hneg.2
    simp only [Affine.negY, map_a₁, map_a₃] at this
    linear_combination this
  have heq := (Affine.equation_iff _ _).1 h.1
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
  set q : AlgebraicNumbers2[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hq
  have hQNeZero : q ≠ 0 := by
    intro h0
    have := congrArg (coeff · 3) h0
    simp [hq] at this
  have hRoot5 : aeval x q = 0 := by
    simp only [hq, map_add, map_mul, aeval_C, aeval_X, map_pow, b₂, b₄, b₆, map_ofNat]
    linear_combination (-4 : ℂ) * heq +
      (2 * y + algebraMap AlgebraicNumbers2 ℂ W.a₁ * x + algebraMap AlgebraicNumbers2 ℂ W.a₃) * hy
  obtain ⟨x', hx'⟩ := exists_algebraic_of_integral (S := AlgebraicNumbers2)
    (isAlgebraic_iff_isIntegral.1 ⟨q, hQNeZero, hRoot5⟩)
  refine ⟨⟨x', hx'⟩, -(W.a₁ * x' + W.a₃) / 2, ?_⟩
  simp only [IntermediateField.algebraMap_apply] at hy
  have hTwoPow3 : ((2 : AlgebraicNumbers2) : ℂ) = 2 := map_ofNat (algebraMap AlgebraicNumbers2 ℂ) 2
  push_cast
  rw [hx', hTwoPow3]
  linear_combination -hy / 2


theorem torsion_covered_by_zmod_sq (hU : CompatiblePeriodPairExists) (hA : ComplexUniformization3) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] :
    ∃ g : ZMod p × ZMod p → W.toAffine.Point, ∀ T, p • T = 0 → T ∈ Set.range g := by
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, hsurj, hKer, -⟩ := hA W L hL
  refine ⟨fun exists_fourth_roots => φ ((exists_fourth_roots.1.val * L.ω₁ + exists_fourth_roots.2.val * L.ω₂) / p), fun T hT => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj T
  rw [← map_nsmul, hKer, PeriodPair.mem_lattice] at hT
  obtain ⟨a, b, hab⟩ := hT
  refine ⟨((a : ZMod p), (b : ZMod p)), ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, hKer, PeriodPair.mem_lattice]
  refine ⟨a / p, b / p, ?_⟩
  have ha : (((a : ZMod p).val : ℤ) : ℂ) = ((a % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have hb : (((b : ZMod p).val : ℤ) : ℂ) = ((b % p : ℤ) : ℂ) := by rw [ZMod.val_intCast]
  have ha' : ((a : ℤ) : ℂ) = p * ((a / p : ℤ) : ℂ) + ((a % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a p).symm
  have hb' : ((b : ℤ) : ℂ) = p * ((b / p : ℤ) : ℂ) + ((b % p : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod b p).symm
  push_cast at ha hb
  rw [nsmul_eq_mul] at hab
  rw [ha, hb]
  field_simp
  linear_combination hab - L.ω₁ * ha' - L.ω₂ * hb'

theorem torsion_mem_of_card_ge (hU : CompatiblePeriodPairExists) (hA : ComplexUniformization3) (W : WeierstrassCurve ℂ)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [NeZero p] (S : Finset W.toAffine.Point) (hcard : p ^ 2 ≤ S.card)
    (hS : ∀ T ∈ S, p • T = 0) (T : W.toAffine.Point) (hT : p • T = 0) : T ∈ S := by
  classical
  obtain ⟨g, hg⟩ := torsion_covered_by_zmod_sq hU hA W hΔ p
  have hsub : S ⊆ Finset.univ.image g := fun T' hT' => by
    obtain ⟨exists_fourth_roots, rfl⟩ := hg T' (hS T' hT')
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  have hle : (Finset.univ.image g).card ≤ S.card := by
    refine Finset.card_image_le.trans (le_trans ?_ hcard)
    simp [ZMod.card, sq]
  rw [Finset.eq_of_subset_of_card_le hsub hle]
  obtain ⟨exists_fourth_roots, rfl⟩ := hg T hT
  exact Finset.mem_image_of_mem g (Finset.mem_univ _)

noncomputable def coeffField (W : WeierstrassCurve AlgebraicNumbers2) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(W.a₁ : ℂ), (W.a₂ : ℂ), (W.a₃ : ℂ), (W.a₄ : ℂ), (W.a₆ : ℂ)}

instance (W : WeierstrassCurve AlgebraicNumbers2) : FiniteDimensional ℚ (coeffField W) := by
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact mem_algebraicClosure_iff'.1 (Subtype.prop _)

instance (W : WeierstrassCurve AlgebraicNumbers2) : NumberField (coeffField W) where

noncomputable def curveOverCoeffField (W : WeierstrassCurve AlgebraicNumbers2) : WeierstrassCurve (coeffField W) where
  a₁ := ⟨W.a₁, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₂ := ⟨W.a₂, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₃ := ⟨W.a₃, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₄ := ⟨W.a₄, IntermediateField.subset_adjoin _ _ (by simp)⟩
  a₆ := ⟨W.a₆, IntermediateField.subset_adjoin _ _ (by simp)⟩

theorem base_change_coeff_curve (W : WeierstrassCurve AlgebraicNumbers2) :
    (curveOverCoeffField W).baseChange ℂ = W.map (algebraMap AlgebraicNumbers2 ℂ) :=
  rfl

theorem odd_prime_torsion_coords_algebraic (hU : CompatiblePeriodPairExists) (hA : ComplexUniformization3) (hB :
    GeometricTorsionProductIdentity)
    (W : WeierstrassCurve AlgebraicNumbers2) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hΔ : W.Δ ≠ 0) (x y : ℂ)
    (h : ((curveOverCoeffField W).baseChange ℂ).toAffine.Nonsingular x y)
    (hP : p • (.some x y h : ((curveOverCoeffField W).baseChange ℂ).toAffine.Point) = 0) :
    (∃ x' : AlgebraicNumbers2, (x' : ℂ) = x) ∧ ∃ y' : AlgebraicNumbers2, (y' : ℂ) = y := by
  classical
  have hDeltaAux : ((curveOverCoeffField W).baseChange ℂ).Δ ≠ 0 := by
    rw [base_change_coeff_curve, map_Δ]
    exact (_root_.map_ne_zero _).2 hΔ
  have hDeltaNe5 : (curveOverCoeffField W).Δ ≠ 0 := by
    intro h0
    apply hDeltaAux
    rw [baseChange, map_Δ, h0, map_zero]
  obtain ⟨e, ⟨he, -⟩, -⟩ := hB (coeffField W) (curveOverCoeffField W) p hDeltaNe5 hp
  let ι : AlgebraicClosure (coeffField W) →ₐ[coeffField W] ℂ := IsAlgClosed.lift
  let S : Finset ((curveOverCoeffField W).baseChange ℂ).toAffine.Point :=
    Finset.univ.image fun v => Affine.Point.map ι (e v)
  have hcard : p ^ 2 ≤ S.card := by
    rw [Finset.card_image_of_injective (f := fun v => Affine.Point.map ι (e v)) _
      ((Affine.Point.map_injective ι).comp he)]
    simp [ZMod.card]
  have hS : ∀ T ∈ S, p • T = 0 := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩
    rw [← map_nsmul, ← map_nsmul, show p • v = 0 by ext i; simp, map_zero, map_zero]
  have hmem := torsion_mem_of_card_ge hU hA _ hDeltaAux p S hcard hS (.some x y h) hP
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, hWitness⟩ := hmem
  rcases hRealization : e v with _ | ⟨x₀, y₀, h₀⟩
  · rw [hRealization] at hWitness
    cases hWitness
  · rw [hRealization, Affine.Point.map_some, Affine.Point.some.injEq] at hWitness
    obtain ⟨rfl, rfl⟩ := hWitness
    exact ⟨exists_algebraic_of_integral ((Algebra.IsIntegral.isIntegral (R := coeffField W) x₀).map ι),
      exists_algebraic_of_integral ((Algebra.IsIntegral.isIntegral (R := coeffField W) y₀).map ι)⟩

end TorsionAlgebraicity

open TorsionAlgebraicity in
theorem prime_torsion_coords_algebraic_holds : TorsionAlgebraicity := by
  intro hU hA hB W p x y h hΔ hp hP
  have := Fact.mk hp
  rcases hp.two_le.eq_or_lt with rfl | h3
  · exact two_torsion_coords_algebraic W x y h hP
  · exact odd_prime_torsion_coords_algebraic hU hA hB W p h3 hΔ x y h hP


end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
