/- Reading edition
Uses uniformization and a geometric torsion product hypothesis to obtain a finite Galois
extension containing a specified root of unity and all p-torsion coordinates of two
curves.
-/

module
public import P.Consequences.T.TorsionIsogenyAndExplicitPrimeBounds
public import P.Consequences.C.ComplexTorsionBasisViaWeierstrassP

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section AuxiliaryLemmas6

variable {K F : Type} [Field K] [Field F] [Algebra K F] {W : WeierstrassCurve F}

private noncomputable def coordinateMinpolyProduct : W.toAffine.Point → Polynomial K
  | .zero => 1
  | .some x y _ => minpoly K x * minpoly K y

private lemma coordinate_substitution_ne_zero (hint : ∀ z : F, IsIntegral K z) (P : W.toAffine.Point) :
    coordinateMinpolyProduct (K := K) P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y _ => exact mul_ne_zero (minpoly.ne_zero (hint x)) (minpoly.ne_zero (hint y))

end AuxiliaryLemmas6

theorem exists_common_galois_torsion_field (hU : CompatiblePeriodPairExists) (hKeyLe : ComplexUniformization3)
    (hTB : GeometricTorsionProductIdentity)
    (K : Type) [Field K] [NumberField K] (W : Fin 2 → WeierstrassCurve K)
    (hW : ∀ i, (W i).Δ ≠ 0) (σ₀ : K →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ), ι.comp (algebraMap K L) = σ₀ ∧
      (∃ ζ : L, ι ζ = rootOfUnity p) ∧
      ∀ i (x y : ℂ) (h : ((W i).map σ₀).toAffine.Nonsingular x y),
        p • WeierstrassCurve.Affine.Point.some x y h = 0 → x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  classical
  choose e he _ using fun i => hTB K (W i) p (hW i) hp
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp0⟩
  obtain ⟨zetaZero, hZetaZero⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) p
  have hint : ∀ z : AlgebraicClosure K, IsIntegral K z := fun z => Algebra.IsIntegral.isIntegral z
  let f : Polynomial K := minpoly K zetaZero * ∏ i, ∏ v, coordinateMinpolyProduct (K := K) (e i v)
  have hfNeZero2 : f ≠ 0 := mul_ne_zero (minpoly.ne_zero (hint _)) (Finset.prod_ne_zero_iff.mpr
    fun i _ => Finset.prod_ne_zero_iff.mpr fun v _ => coordinate_substitution_ne_zero hint _)
  have hCoord : ∀ i v, coordinateMinpolyProduct (K := K) (e i v) ∣ f := fun i v =>
    dvd_mul_of_dvd_right ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ v, coordinateMinpolyProduct (K := K) (e i v)) (Finset.mem_univ i))) _
  let L := IntermediateField.adjoin K (f.rootSet (AlgebraicClosure K))
  have hL : ∀ z, minpoly K z ∣ f → z ∈ L := fun z hz => IntermediateField.subset_adjoin K _
    (Polynomial.mem_rootSet.mpr ⟨hfNeZero2, Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hz
      (minpoly.aeval K z)⟩)
  have hsplit : Polynomial.IsSplittingField K L f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have : Normal K L := Normal.of_isSplittingField f
  have : IsGalois K L := IsGalois.mk
  have : NumberField L := NumberField.of_module_finite K L
  let : Algebra K ℂ := σ₀.toAlgebra
  let ι₁ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let ι : L →+* ℂ := (ι₁.comp L.val).toRingHom
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    ?_, ?_, ?_⟩
  · ext a
    exact ι₁.commutes a
  · have hξ : IsPrimitiveRoot (ι₁ zetaZero) p := hZetaZero.map_of_injective ι₁.toRingHom.injective
    have hr : rootOfUnity p ^ p = 1 := by
      rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨k, -, hk⟩ := hξ.eq_pow_of_pow_eq_one hr
    exact ⟨⟨zetaZero, hL zetaZero (dvd_mul_right _ _)⟩ ^ k, by rw [map_pow]; exact hk⟩
  · intro i x y h hP
    have hΔ : ((W i).map σ₀).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ₀).mpr (hW i)
    obtain ⟨Λ, e', -, -, -, hMemRange10, -⟩ := exists_torsion_basis_weierstrass hU hKeyLe _ hΔ p
    let g : (Fin 2 → ZMod p) → ((W i).map σ₀).toAffine.Point :=
      fun v => WeierstrassCurve.Affine.Point.map (W' := W i) ι₁ (e i v)
    have hg : ∀ v, p • g v = 0 := fun v => by
      have hWitness : p • v = 0 := by
        ext j
        simp
      have key : p • e i v = 0 := by rw [← map_nsmul, hWitness, map_zero]
      have hMapEq12 := congrArg (WeierstrassCurve.Affine.Point.map (W' := W i) ι₁) key
      rw [map_nsmul, map_zero] at hMapEq12
      exact hMapEq12
    choose φ hφ using fun v => AddMonoidHom.mem_range.mp (hMemRange10 (g v) (hg v))
    have hPhiInj : Function.Injective φ := fun v v' hWitness =>
      (he i).1 (WeierstrassCurve.Affine.Point.map_injective (W' := W i) ι₁
        (show g v = g v' by rw [← hφ v, ← hφ v', hWitness]))
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp (hMemRange10 _ hP)
    obtain ⟨v, rfl⟩ := Finite.injective_iff_surjective.mp hPhiInj w
    rw [hφ v] at hw
    simp only [g] at hw
    have hc := hCoord i v
    cases hRealization : e i v with
    | zero =>
      rw [hRealization] at hw
      cases hw
    | some x' y' h' =>
      rw [hRealization, WeierstrassCurve.Affine.Point.map_some] at hw
      rw [hRealization] at hc
      obtain ⟨rfl, rfl⟩ := WeierstrassCurve.Affine.Point.some.inj hw
      exact ⟨RingHom.mem_fieldRange.mpr ⟨⟨x', hL x' ((dvd_mul_right _ _).trans hc)⟩, rfl⟩,
        RingHom.mem_fieldRange.mpr ⟨⟨y', hL y' ((dvd_mul_left _ _).trans hc)⟩, rfl⟩⟩

end ArithmeticResults
