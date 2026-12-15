/- Reading edition
Applies determinant compatibility and the geometric torsion product identity to a Galois
action represented by a matrix on a full p-torsion basis over a number field.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds
public import P.Consequences.G.GaloisDeterminantCyclotomicCompatibilityPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
theorem torsion_action_det_eq_cyclotomic_character (hPowLe8 : GaloisDetCyclotomicCompatibility) (hTB :
    GeometricTorsionProductIdentity) {K L : Type}
    [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (W : WeierstrassCurve K) (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (σ : L ≃ₐ[K] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
      e (M.mulVec v)) : σ ζ = ζ ^ M.det.val := by
  obtain ⟨he, -⟩ := he
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W) ι
  have hΦ : Function.Injective Φ := WeierstrassCurve.Affine.Point.map_injective _
  let e' : (Fin 2 → ZMod p) →+ GeometricPoints W := Φ.comp e
  have hvAux6 (v : Fin 2 → ZMod p) : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  obtain ⟨e₀, ⟨he₀, hr₀⟩, -⟩ := hTB K W p hW hp
  let g : (Fin 2 → ZMod p) ≃ {T : GeometricPoints W // p • T = 0} :=
    Equiv.ofBijective (fun v => ⟨e₀ v, by rw [← map_nsmul, hvAux6, map_zero]⟩)
      ⟨fun v w h => he₀ (congrArg Subtype.val h), fun T => by
        obtain ⟨v, hWitness⟩ := hr₀ T.1 T.2
        exact ⟨v, Subtype.ext hWitness⟩⟩
  let f : (Fin 2 → ZMod p) → {T : GeometricPoints W // p • T = 0} :=
    fun v => ⟨e' v, by rw [← map_nsmul, hvAux6, map_zero]⟩
  have hf : Function.Injective f := fun v w h => he (hΦ (congrArg Subtype.val h))
  have hgf : Function.Surjective (g.symm ∘ f) :=
    Finite.injective_iff_surjective.1 (g.symm.injective.comp hf)
  have heBound2 : IsTorsionBasis W p e' := by
    refine ⟨fun v w h => he (hΦ h), fun T hT => ?_⟩
    obtain ⟨v, hWitness⟩ := hgf (g.symm ⟨T, hT⟩)
    exact ⟨v, congrArg Subtype.val (g.symm.injective hWitness)⟩
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ.liftNormal (AlgebraicClosure K)
  have hτ (x : L) : τ (ι x) = ι (σ x) := σ.liftNormal_commutes (AlgebraicClosure K) x
  have hcomp : (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp ι =
      ι.comp (σ : L →ₐ[K] L) := AlgHom.ext hτ
  have hact (v : Fin 2 → ZMod p) : galoisAction W τ (e' v) = e' (M.mulVec v) := by
    change WeierstrassCurve.Affine.Point.map (W' := W)
      (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (Φ (e v)) = Φ (e (M.mulVec v))
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp, ← WeierstrassCurve.Affine.Point.map_map, hM]
  have key := hPowLe8 K W p hW e' heBound2 (ι ζ) (hζ.map_of_injective ι.injective) τ M hact
  exact ι.injective ((hτ ζ).symm.trans (key.trans (map_pow ι ζ _).symm))

end ArithmeticResults
