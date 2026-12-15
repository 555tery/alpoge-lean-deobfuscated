/- Reading edition
Defines algebraic and Galois equivariant homomorphisms of geometric points and proves that
algebraicity is preserved by composition, addition and negation.
-/

import P.ExplicitBounds.E.EtaleChartsAndSectionDifferentials
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

section

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : AlgebraicIntermediateField}

def IsAlgebraicHom {A : AbelianVariety4 K} {B : AbelianVariety4 F} (φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B) :
    Prop :=
  ∃ f : pullback A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap3 (algebraMap F RationalAlgebraicClosure) ∧
    ∀ (P : AlgebraicPoints2 A) (s : Spec (.of RationalAlgebraicClosure) ⟶ pullback A.X.hom
      (specMap3 (algebraMap K RationalAlgebraicClosure))),
      s ≫ pullback.fst _ _ = P.toSchemeHom → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).toSchemeHom = s ≫ f

structure IsEquivariantAlgebraicHom {A B : AbelianVariety4 K} (φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B) : Prop where
  alg : IsAlgebraicHom φ
  smul : ∀ (g : absoluteFixingGroup K) P, φ (g • P) = g • φ P

attribute [instance] PadicEmbeddingAbove.prime

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : AlgebraicIntermediateField}

def UniformizationEmbeddingTransfer : Prop :=
  ∀ (K : AlgebraicIntermediateField) (X : AbelianVariety4 K) (U : X.X.left.Opens) (t : Fin (dimension2 X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dimension2 X) → ℂ) →+ Points2 X σ), IsNormalizedComplexUniformization t u →
    ∃ v : (Fin (dimension2 X) → ℂ) →+ Points2 X τ, IsNormalizedComplexUniformization t v

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : AlgebraicIntermediateField}

theorem is_algebraic_hom_iff_over_morphism {A : AbelianVariety4 K} {B : AbelianVariety4 F}
    {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} : IsAlgebraicHom φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (specMap3 (algebraMap K RationalAlgebraicClosure)) ≫ specMap3
      (algebraMap F RationalAlgebraicClosure))
      ⟶ B.X, ∀ (P : AlgebraicPoints2 A) (s : specOver3 (algebraMap F RationalAlgebraicClosure) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.toSchemeHom → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).toOverHom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AlgebraicIntermediateField}

theorem is_algebraic_hom_id (A : AbelianVariety4 K) : IsAlgebraicHom (AddMonoidHom.id (AlgebraicPoints2 A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem IsAlgebraicHom.comp {A : AbelianVariety4 K} {B : AbelianVariety4 F} {C : AbelianVariety4 M}
    {ψ : AlgebraicPoints2 B →+ AlgebraicPoints2 C}
    {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (hψ : IsAlgebraicHom ψ) (hφ : IsAlgebraicHom φ) :
      IsAlgebraicHom (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem IsAlgebraicHom.add {A : AbelianVariety4 K} {B : AbelianVariety4 F}
    {φ ψ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (hφ : IsAlgebraicHom φ)
    (hψ : IsAlgebraicHom ψ) : IsAlgebraicHom (φ + ψ) := by
  rw [is_algebraic_hom_iff_over_morphism] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem IsAlgebraicHom.neg2 {A : AbelianVariety4 K} {B : AbelianVariety4 F}
    {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (hφ : IsAlgebraicHom φ) :
    IsAlgebraicHom (-φ) := by
  rw [is_algebraic_hom_iff_over_morphism] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end ArithBounds.AbelianVariety2

end

end

namespace ArithBounds.AbelianVariety2

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem differential_span_base_change [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, HasDifferentialExpansion o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    HasDifferentialExpansion (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := HasDifferentialExpansion.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (HasDifferentialExpansion.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end ArithBounds.AbelianVariety2
