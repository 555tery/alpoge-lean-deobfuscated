/- Reading edition
Constructs a projective group functor from affine charts and homogeneous equations, with
functorial point maps and coordinates matching the original abelian variety.
-/

import P.AdditionalResults.A.AffineChartEvaluationAndCoordinates
import P.AdditionalResults.I.IdealCriterionForOpenFactorization
import P.AdditionalResults.H.HomogeneousEquationsFromAffineCharts

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2

noncomputable section

namespace AbelianVariety2

variable {K : Ground2} (A : AbelianVariety2 K)

instance instIsCommMonObj : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def specOverMap4 (f : R →ₐ[K] S) :
    Over.mk (specMap2 (algebraMap K S)) ⟶ Over.mk (specMap2 (algebraMap K R)) :=
  Over.homMk (specMap2 (f : R →+* S)) (by
    simp only [Over.mk_hom, specMap2]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem spec_over_id : specOverMap4 (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [specOverMap4, specMap2]

theorem spec_over_comp (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    specOverMap4 (f'.comp f) = specOverMap4 f' ≫ specOverMap4 f := by
  ext1
  simp [specOverMap4, specMap2, ← Spec.map_comp]
  rfl

def pointsMapOfAlgHom (f : R →ₐ[K] S) : A.RationalPoint2 (algebraMap K R) →* A.RationalPoint2 (algebraMap K S) where
  toFun P := specOverMap4 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end AbelianVariety2

open AbelianVariety2

variable {K : Ground2} {A : AbelianVariety2 K} {r : ℕ} (c : A.importedCharts (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def projectiveGroupFunctorOfCharts (hWitness : ∀ i k, c.chartEvalHom3 k (ρ i) = 0)
    (hk : ∀ k q, c.chartEvalHom3 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : ProjectiveGroupFunctor ρ where
  CoordinateFamily R _ _ := Additive (A.RationalPoint2 (algebraMap K R))
  group R _ _ := inferInstance
  map f := (pointsMapOfAlgHom f).toAdditive
  map_id P := by
    change specOverMap4 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [spec_over_id, Category.id_comp]
  map_map f f' P := by
    change specOverMap4 f' ≫ specOverMap4 f ≫ Additive.toMul P = specOverMap4 (f'.comp f) ≫ Additive.toMul P
    rw [spec_over_comp, Category.assoc]
  FieldInequalityAt P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = value2 P.toMul.left _ (c.ratio j i)
  degreeBound30 _ := True
  chartOf2 _ := trivial
  pointLift := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => value2 P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.value_ratio_self hP, fun i => ?_⟩
    rw [aeval_def, ← c.value_residue_alg_hom _ hP, hWitness, value_eq_section_eval hP, map_zero]
  exists_point_of_chart_solution := by
    intro R _ _ j x _ hxj hρ
    have surj := c.residue_alg_hom_surjective j
    let φ := (c.chartEvalHom3 j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.chartEvalHom3 j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [AbelianVariety2.importedCharts.chartEvalHom3, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, hVal2⟩ := c.exists_point_of_bounded φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = value2 P.left _ (c.ratio j i)
    rw [hVal2]
    have := hφ (X i)
    simp only [AbelianVariety2.importedCharts.chartEvalHom3, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.ext_of_chart_ratios hP hQ fun i => (hx i).symm.trans (hy i)
  compatible3 := by
    rintro R _ _ P i j x y ⟨hjAux2, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi hjAux2
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.mem_chart_iff_is_unit_ratio hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  mapsTo3 := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := value_spec_map hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = value2 (specMap2 (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := exists_ideal_preimage_top_iff P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem projective_group_model_exists : ProjectiveGroupModel := by
  intro K A r c
  obtain ⟨n, ρ, hh, hWitness, hk⟩ := exists_dual_of_linearIndependent c
  refine ⟨n, ρ, projectiveGroupFunctorOfCharts c ρ hWitness hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = value2 P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = value2 P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end AbelianSetting2
