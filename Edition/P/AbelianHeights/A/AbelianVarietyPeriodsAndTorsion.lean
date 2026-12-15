/- Reading edition
Defines abelian varieties as proper geometrically integral group schemes over fields,
together with their points, complex uniformizations, period matrices, and torsion
conditions.
-/

module
public import P.AbelianHeights.T.TopFormHeightOverThetaFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety2 (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety2.grp AbelianVariety2.proper AbelianVariety2.integral

namespace AbelianVariety2

variable {F : Type} [Field F]

abbrev specOver2 {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : AbelianVariety2 F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def points2 (A : AbelianVariety2 F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver2 i ⟶ A.toOver)

open MonObj in
instance (A : AbelianVariety2 F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points2 i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver2 i ⟶ A.toOver)))

def pointsMap2 (A : AbelianVariety2 F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.points2 i →+ A.points2 i' where
  toFun P := Additive.ofMul ((Over.homMk (U := specOver2 i') (V := specOver2 i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : AbelianVariety2 F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety2 F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev functionField2 (A : AbelianVariety2 F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety2 F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AbelianVariety2 F) : Algebra F A.functionField2 :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def sectionValue2 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsNormalizedUniformization {A : AbelianVariety2 F} {σ : F →+* ℂ} {I : Type} [Fintype I]
    {U : A.toOver.left.Opens} (t : I → Γ(A.toOver.left, U)) (u : (I → ℂ) →+ A.points2 σ) : Prop where
  surjective : Function.Surjective u
  isOpenPreimage : ∀ (V : A.toOver.left.Opens) (s : Γ(A.toOver.left, V)),
    IsOpen {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue2 (Additive.toMul (u z)).left V s)
      {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V}
  zero_mem : ⊤ ≤ (Additive.toMul (u 0)).left ⁻¹ᵁ U
  hasFDerivAt : HasFDerivAt (fun z i => sectionValue2 (Additive.toMul (u z)).left U (t i))
    (ContinuousLinearMap.id ℂ (I → ℂ)) 0

def hasPeriodMatrix (A : AbelianVariety2 F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) :
    Prop :=
  ∃ (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
    (u : (Fin A.dim → ℂ) →+ A.points2 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ),
    IsNormalizedUniformization t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def hasSiegelPeriodMatrix (A : AbelianVariety2 F) : Prop :=
  ∃ (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), sourceSiegel Ω ∧ A.hasPeriodMatrix σ Ω

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev geometricPoints2 (A : AbelianVariety2 K) : Type := A.points2 (algebraMap K (AlgebraicClosure ℚ))

def galoisActionOnPoints (A : AbelianVariety2 K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.geometricPoints2 →+ A.geometricPoints2 :=
  A.pointsMap2 (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def IsInertiaAt2 (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def HasGoodReductionAt2 (A : AbelianVariety2 K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), IsInertiaAt2 w γ →
    ∀ (n : ℕ) (P : A.geometricPoints2), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.galoisActionOnPoints γ hγ P = P

def torsionDefinedOver (A : AbelianVariety2 K) (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (j : L →ₐ[K] AlgebraicClosure ℚ) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    (∀ x : L, γ (j x) = j x) → ∀ P : A.geometricPoints2, n • P = 0 → A.galoisActionOnPoints γ hγ P = P

end NumberField

end AbelianVariety2

def IsCompositum2 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] (a : K →+* L) (b : K →+* E)
    (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end ArithmeticCore.AbelianHeights2
