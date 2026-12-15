/- Reading edition
Lifts complex torsion points generating stable cyclic subgroups to geometric points of
equal order and applies an assumed torsion bound for curves without complex
multiplication.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.C.ComplexEmbeddingsAreConjugate
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinates
public import P.Consequences.A.AlgebraicNumbersInEmbeddingRange
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem exists_lift_of_algebraic_coords {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, mapAffinePointTo ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := mem_range_of_is_algebraic_rat ι hx
  obtain ⟨y', rfl⟩ := mem_range_of_is_algebraic_rat ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem map_geometric_point_galois {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (hTauCommutes : ∀ x, τ (ι x) = ι (g x)) (P : GeometricPoints W₁) :
    mapAffinePointTo τ hτ (mapAffinePointTo ι hι P) = mapAffinePointTo ι hι (galoisAction W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galoisAction W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := map_affine_point_to_some ι hι hxy
    obtain ⟨h₂, e₂⟩ := map_affine_point_to_some τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galoisAction W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := map_affine_point_to_some ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hTauCommutes x, hTauCommutes y⟩

theorem exists_stable_geometric_torsion (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      mapAffinePointTo (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : GeometricPoints (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, galoisAction (W.map f) g T ∈ AddSubgroup.zmultiples T := by
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have hMapKappaNeZero : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hMapKappaNeZero, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  obtain ⟨T, hT⟩ : ∃ T, mapAffinePointTo ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact exists_lift_of_algebraic_coords ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (map_affine_point_to_injective ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate ι (ι.comp (g : L →+* L))
  have hKappaAction : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← hMapKappaNeZero]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact hKappaAction (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW hKappaAction)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, map_affine_point_to_injective ι hρ ?_⟩
  rw [map_zsmul, hk, map_geometric_point_galois (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem stable_complex_torsion_order_le {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (hΔ : W.Δ ≠ 0) (hExpFactor :
    NoComplexMultiplication W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      mapAffinePointTo (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := exists_stable_geometric_torsion hΔ σ f κ hf P hP hstab
  have hDeltaMap : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have hMapNoCM : NoComplexMultiplication (W.map f) := fun σ' L hL α hα =>
    hExpFactor (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m hDeltaMap hMapNoCM hm hTs

end ArithmeticResults.DegreeTheory
