/- Reading edition
Defines identity and composition for theta transformations and proves that their matrix
actions preserve the Siegel upper half-space.
-/

module
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open ArithmeticCore.HeightUnderFieldExtension

def ThetaChartTransformation.identity3 (g M : ℕ) : ThetaChartTransformation g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  map_eq2 := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  hNeZero40 := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  perm3 := Equiv.refl _
  exponent := fun _ => 0
  slope2 := 0
  offset3 := 0
  preservesMembership := fun _ _ h => h
  preservesRelation := fun _ _ h => h
  hPerm3 := fun _ _ _ => by simp
  gradientDet_eq_det_mul := fun _ _ _ => by simp
  fderiv_eq2 := fun _ => by simp

theorem ThetaChartTransformation.act_mem_source_siegel {M : ℕ} (Γ : ThetaChartTransformation g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) : sourceSiegel (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := exists_siegelChart_point hτ 1
  have h : sourceSiegel (symmetricMatrixOfCoordinates (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.map_eq2 x, hx] at h

def ThetaChartTransformation.comp {M : ℕ} (Γ₂ Γ₁ : ThetaChartTransformation g M) : ThetaChartTransformation g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  map_eq2 := fun x => by
    have h : symmetricMatrixOfCoordinates (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (symmetricMatrixOfCoordinates (Γ₁.map x.1)) :=
      Γ₂.map_eq2 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_eq2 x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (symmetricMatrixOfCoordinates (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.map_eq2 x, mul_assoc]
  hNeZero40 := fun τ hτ => mul_ne_zero (Γ₁.hNeZero40 τ hτ) (Γ₂.hNeZero40 _ (Γ₁.act_mem_source_siegel hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  perm3 := Γ₁.perm3.trans Γ₂.perm3
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  slope2 := Γ₁.slope2 + Γ₂.slope2
  offset3 := Γ₁.offset3 + Γ₂.offset3
  preservesMembership := fun a s h => Γ₂.preservesMembership _ _ (Γ₁.preservesMembership a s h)
  preservesRelation := fun a b h => Γ₂.preservesRelation _ _ (Γ₁.preservesRelation a b h)
  hPerm3 := fun τ hτ a => by
    rw [Γ₁.hPerm3 τ hτ a, Γ₂.hPerm3 _ (Γ₁.act_mem_source_siegel hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  gradientDet_eq_det_mul := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.gradientDet_eq_det_mul τ hτ E, Γ₂.gradientDet_eq_det_mul _ (Γ₁.act_mem_source_siegel hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  fderiv_eq2 := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((siegelChartOpen g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((siegelChartOpen g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) =
        thetaRootOfUnity M ^ Γ₂.slope2 * Γ₂.factor (symmetricMatrixOfCoordinates (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.fderiv_eq2 ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.fderiv_eq2 x,
      Γ₁.map_eq2 x]
    simp only [pow_add, mul_pow]
    ring

theorem ThetaChartTransformation.refl_act (g M : ℕ) : (ThetaChartTransformation.identity3 g M).act = fun τ => τ := rfl

theorem ThetaChartTransformation.comp_act {M : ℕ} (Γ₂ Γ₁ : ThetaChartTransformation g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end ArithmeticCore.AbelianHeights2
