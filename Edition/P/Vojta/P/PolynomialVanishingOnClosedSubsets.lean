/- Reading edition
Constructs a monic rational polynomial vanishing at every affine coordinate value arising
from a point of a given proper closed subset of the projective line.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma map_polynomial_eq_eval2 {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma genericPoint_notMem_proper_closed (Z : TopologicalSpace.Closeds projectiveLine) (hDataZ : Z ≠ ⊤) :
    genericPoint projectiveLine ∉ Z := by
  intro h
  apply hDataZ
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma exists_nonzero_section_vanishing (Z : TopologicalSpace.Closeds projectiveLine)
    (hDataZ : Z ≠ ⊤) : ∃ g : Γ(projectiveLine, chartOpen 0), g ≠ 0 ∧
      ∀ x ∈ chartOpen 0, x ∈ Z → x ∉ projectiveLine.basicOpen g := by
  have hU : IsAffineOpen (chartOpen 0) :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_degree_one 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint projectiveLine ∈ chartOpen 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (chartOpen 0))
    exact (genericPoint_specializes y.1).mem_open (chartOpen 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ chartOpen 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx hxNotIn
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set projectiveLine) := by
      change hU.fromSpec _ ∈ (Z : Set projectiveLine)
      rw [hU.fromSpec_primeIdealOf]
      exact hxNotIn
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply genericPoint_notMem_proper_closed Z hDataZ
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set projectiveLine) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, hgAux3, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx hxNotIn hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ projectiveLine.basicOpen g := by
    change hU.fromSpec _ ∈ projectiveLine.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx hxNotIn hgAux3)

private lemma aeval_residue_eq_zero_of_not_basicOpen (e : Γ(projectiveLine, chartOpen 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : projectiveLine) (hx : x ∈ chartOpen 0),
      algebraMap _ projectiveLine.functionField
          (projectiveLine.presheaf.germ (chartOpen 0) x hx (e.symm Polynomial.X)) =
        lineCoordinates (0 + 1) / lineCoordinates 0)
    (g : Γ(projectiveLine, chartOpen 0)) (x : projectiveLine) (hx : x ∈ chartOpen 0)
    (hxg : x ∉ projectiveLine.basicOpen g) (s : projectiveLine.presheaf.stalk x)
    (hs : algebraMap _ projectiveLine.functionField s = affineCoordinate)
    (F : Type) [Field F] [Algebra ℚ F] (ι : projectiveLine.residueField x ≃+* F) :
    Polynomial.aeval (ι ((projectiveLine.residue x).hom s)) (e g) = 0 := by
  have hX : projectiveLine.presheaf.germ (chartOpen 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (projectiveLine.presheaf.stalk x)
      projectiveLine.functionField
    rw [he x hx, hs]
    simp [lineCoordinates]
  let φ : Polynomial ℚ →+* projectiveLine.presheaf.stalk x :=
    (projectiveLine.presheaf.germ (chartOpen 0) x hx).hom.comp e.symm.toRingHom
  let ψ : projectiveLine.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (projectiveLine.residue x).hom
  have hφ : φ (e g) = projectiveLine.presheaf.germ (chartOpen 0) x hx g := by
    simp [φ]
  have hUnit : ¬ IsUnit (projectiveLine.presheaf.germ (chartOpen 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (projectiveLine.presheaf.germ (chartOpen 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hUnit
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have hRealization : (ψ.comp φ) Polynomial.X = ι ((projectiveLine.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← hRealization, ← map_polynomial_eq_eval2]
  exact hres

theorem closed_subset_poly_of_chart_sections : ClosedSubsetPolyOfChartSections := by
  intro hPolyBound4 Z hDataZ
  obtain ⟨e, he⟩ := hPolyBound4 0
  obtain ⟨g, hg0, hDepAux⟩ := exists_nonzero_section_vanishing Z hDataZ
  have hfNeZero2 : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hfNeZero2, ?_⟩
  intro F _ _ P s hs hPCast
  let x : projectiveLine := P.pt
  let s' : projectiveLine.presheaf.stalk x := s
  have hs' : algebraMap _ projectiveLine.functionField s' = affineCoordinate := hs
  have hx : x ∈ chartOpen 0 := (affine_coord_regular_iff x).1.2 ⟨s', hs'⟩
  have hRoot5 :
      Polynomial.aeval (P.iso ((projectiveLineModel.X.residue P.pt).hom s)) (e g) = 0 :=
    aeval_residue_eq_zero_of_not_basicOpen e he g x hx (hDepAux x hx hPCast) s' hs' F P.iso
  simp [hRoot5]

end ArithmeticCore.V.SchemeSetting2
