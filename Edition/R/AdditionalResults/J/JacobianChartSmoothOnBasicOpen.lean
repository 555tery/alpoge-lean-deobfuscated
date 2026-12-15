/- Reading edition
Identifies the basic open of affine space where a Jacobian minor is invertible with the
spectrum of a localized coordinate ring, and deduces that the induced coordinate chart map
is smooth there.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.P.PolynomialGraphPresentationAndJacobian
import R.AdditionalResults.A.AffineCoordinateAndEquationMap
import R.AdditionalResults.G.GraphJacobianOpenSmoothProjection
import R.AdditionalResults.J.JacobianMinorGraphLocalizationSmoothness
import R.AdditionalResults.A.AffineSpacePolynomialSections
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def polyOfSection (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem polyOfSection_spec (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (polyOfSection k M n q F j) = F j :=
  (polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def chartVarEmbedding (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem chartVarEmbedding_injective (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (chartVarEmbedding.{u} M n q s) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) x
      = Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) y :=
    congrArg ULift.down h
  have hxy : x = y := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := by simpa using h'
        exact congrArg Sum.inl hab
      | inr j => simp at h'
    | inr i =>
      cases y with
      | inl b => simp at h'
      | inr j =>
        simp only [Sum.elim_inr, Sum.inr.injEq] at h'
        exact congrArg Sum.inr (hs h')
  exact congrArg ULift.up hxy

def jacobianMatrix3 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (polyOfSection k M n q F j)

theorem jacobianMatrix_apply (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    jacobianMatrix3 k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (polyOfSection k M n q F j) := rfl

def chartCoordinates4 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => polyOfSection k M n q F j) i.down

theorem chartCoordinates_inl (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    chartCoordinates4 k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem chartCoordinates_inr (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    chartCoordinates4 k M n q F (ULift.up (Sum.inr j)) = polyOfSection k M n q F j := rfl

private theorem det_minor_eq_jacobian_det (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (columnMinor2 (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)).det =
      (jacobianMatrix3 k M n q F s).det := by
  have hInd2 : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have hXNeZero : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (columnMinor2 (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (polyOfSection k M n q F j))
          0 (jacobianMatrix3 k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, selectedJacobianMatrix_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) =
            (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) a b
        by_cases h : a = b
        · subst h
          rw [MvPolynomial.pderiv_X_self, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne h]
          exact hXNeZero _ _ fun hc => h (Sum.inl_injective (hInd2 _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine hXNeZero _ _ ?_
        intro hc
        have hc' := hInd2 _ _ hc
        simp at hc'
      | inr j => rfl
  have hDetEq23 := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (columnMinor2 (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hDetEq23
  exact hDetEq23.symm

theorem jacobianMinor_eq_det (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s) =
      polynomialGraphEquiv (chartCoordinates4 k M n q F) (jacobianMatrix3 k M n q F s).det := by
  have h := det_minor_eq_jacobian_det k M n q F s
  show polynomialGraphEquiv (chartCoordinates4 k M n q F)
      (columnMinor2 (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)).det =
    polynomialGraphEquiv (chartCoordinates4 k M n q F) (jacobianMatrix3 k M n q F s).det
  rw [h]

def jacobianDetSection (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (jacobianMatrix3 k M n q F s).det

theorem jacobianDetSection_eq (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    jacobianDetSection k M n q F s =
      polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm
          (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))) := by
  have h := jacobianMinor_eq_det k M n q F s
  unfold jacobianDetSection
  rw [h, AlgEquiv.symm_apply_apply]

def localizationSpecMap (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (GraphJacobianLocalization (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))) ⟶
      Spec (CommRingCat.of (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))
      (GraphJacobianLocalization (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))))

theorem localizationSpecMap_isOpenImmersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (localizationSpecMap k M n q F s) := by
  unfold localizationSpecMap
  infer_instance

instance instIsOpenImmersionLocalizationSpecMap (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (localizationSpecMap k M n q F s) :=
  localizationSpecMap_isOpenImmersion k M n q F s

def basicOpenToSpec2 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))) :=
  ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (jacobianDetSection k M n q F s)).ι ≫
    (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom))

private def specIsoOfRingEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem isIso_spec_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(specIsoOfRingEquiv e).inv, ?_, ?_⟩
  · exact (specIsoOfRingEquiv e).hom_inv_id
  · exact (specIsoOfRingEquiv e).inv_hom_id

theorem basicOpenToSpec_isOpenImmersion (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (basicOpenToSpec2 k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom))) :=
    isIso_spec_ringEquiv ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv)
  unfold basicOpenToSpec2
  infer_instance

instance instIsOpenImmersionBasicOpenToSpec (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (basicOpenToSpec2 k M n q F s) :=
  basicOpenToSpec_isOpenImmersion k M n q F s

private theorem comp_base_apply2 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem range_comp_base2 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (comp_base_apply2 f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, comp_base_apply2 f g x⟩

private theorem image_comp_base {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (comp_base_apply2 f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, comp_base_apply2 f g x⟩

private theorem image_preimage_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ⇑e.hom.base '' ((e.hom ⁻¹ᵁ U : X.Opens) : Set ↥X) = (U : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⇑e.inv.base y, ?_, Scheme.inv_hom_apply e y⟩
    show ⇑e.hom.base (⇑e.inv.base y) ∈ (U : Set ↥Y)
    rw [Scheme.inv_hom_apply e y]
    exact hy

private theorem image_iso_eq_preimage_inv {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem image_basicOpen_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  have h2 : (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))
      = (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)) := by
    have h2' : (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
        = (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)) :=
      basicOpen_eq_of_affine _
    exact h2'.symm
  have h3 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        ((Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)))
      = (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))) :=
    Scheme.preimage_basicOpen (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) _
  have h4 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((e.symm.toRingHom) (e a)) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom))) (e a)).symm
  have h5 : (e.symm.toRingHom) (e a) = a := by simp
  have h6 : (Spec (CommRingCat.of A)).basicOpen
               ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have hab2 : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact h6
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    image_iso_eq_preimage_inv (specIsoOfRingEquiv e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) hab2)

theorem range_localizationSpecMap_eq (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(localizationSpecMap k M n q F s).base =
      Set.range ⇑(basicOpenToSpec2 k M n q F s).base := by
  have hL : Set.range ⇑(localizationSpecMap k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)) :
        Set (PrimeSpectrum (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))) :=
    graphJacobian_range_eq_basicOpen (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)
  have hR1 : Set.range ⇑(basicOpenToSpec2 k M n q F s).base
      = ⇑((affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s)).ι).base :=
    range_comp_base2
      (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s)).ι)
      ((affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s)).ι).base
      = (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s) :
          (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have hOpen7 : (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s)
      = (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (jacobianMatrix3 k M n q F s).det) :=
    basic_open_eq_preimage_prime_basic_open k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (jacobianMatrix3 k M n q F s).det
  have hActionEq : ⇑(affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s) :
          (affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (jacobianMatrix3 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [hOpen7]
    exact image_preimage_iso (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (jacobianMatrix3 k M n q F s).det)
  have hDetEq23 : (jacobianMatrix3 k M n q F s).det
      = ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv)
          (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)) := by
    rw [jacobianMinor_eq_det]
    simp
  have hSpecMapImage : ⇑(Spec.map (CommRingCat.ofHom
        ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (jacobianMatrix3 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)) :
          Set (PrimeSpectrum (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))) := by
    rw [hDetEq23]
    exact image_basicOpen_ringEquiv ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv)
      (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))
  have hMorphismRange : Set.range ⇑(basicOpenToSpec2 k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (graphJacobianMinor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)) :
          Set (PrimeSpectrum (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))) := by
    rw [hR1, hD, image_comp_base, hActionEq]
    exact hSpecMapImage
  exact hL.trans hMorphismRange.symm

def basicOpenLocalizationIso (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (GraphJacobianLocalization (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))) ≅
      ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (localizationSpecMap k M n q F s) (basicOpenToSpec2 k M n q F s)
    (range_localizationSpecMap_eq k M n q F s)

theorem basicOpenLocalizationIso_inv_comp (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (basicOpenLocalizationIso k M n q F s).inv ≫ localizationSpecMap k M n q F s =
      basicOpenToSpec2 k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (localizationSpecMap k M n q F s)
    (basicOpenToSpec2 k M n q F s) (range_localizationSpecMap_eq k M n q F s)

def localizationToChartSpec (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (GraphJacobianLocalization (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (GraphJacobianLocalization (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s))))

private theorem coordinateRingHom_X (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))) (MvPolynomial.X i)
      = chartCoordinates4 k M n q F i := by
  simp [polynomialGraph_algebraMap_apply]

private theorem coordinateRingHom_comp_C (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [polynomialGraph_algebraMap_apply, MvPolynomial.algebraMap_eq]

private theorem comp_app_top_apply {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem chartMap_basicOpen_eq (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    coordinateEquationMap k M n q F
        ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (jacobianDetSection k M n q F s)) =
      (basicOpenLocalizationIso k M n q F s).inv ≫ localizationToChartSpec k M n q F s ≫
        (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have hSign5 : basicOpenToSpec2 k M n q F s =
      ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (jacobianDetSection k M n q F s)).ι ≫
        (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : localizationToChartSpec k M n q F s =
      localizationSpecMap k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))) :=
    graphJacobian_projection_factor (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)
  have hTailBound : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))) ⟶ Z),
      (basicOpenLocalizationIso k M n q F s).inv ≫ localizationSpecMap k M n q F s ≫ g
        = basicOpenToSpec2 k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, basicOpenLocalizationIso_inv_comp]
  have key : (basicOpenLocalizationIso k M n q F s).inv ≫ localizationToChartSpec k M n q F s ≫
        (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s)).ι ≫
          (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))))) ≫
              (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, hTailBound, hSign5, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s)).ι ≫
          (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))))) ≫
              (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s)).ι ≫
          affineSpaceProjection k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, coordinateRingHom_comp_C k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (coordinateEquationMap k M n q F
          ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (jacobianDetSection k M n q F s)).ι ≫
          (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (PolynomialGraphAlgebra (chartCoordinates4 k M n q F))))) ≫
              (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (polynomial_section_equiv_symm_apply k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (polynomial_section_equiv_symm_coord k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (chartCoordinates4 k M n q F i) := by
      rw [← coordinateRingHom_X k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((polynomialGraphEquiv (chartCoordinates4 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (PolynomialGraphAlgebra (chartCoordinates4 k M n q F)))))))
        (MvPolynomial.X i)).symm
    have e3 : (Scheme.Hom.appTop (affineSpaceSpecIso2 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (chartCoordinates4 k M n q F i))
        = polynomialSectionEquiv k (ULift.{u, 0} (Fin M ⊕ Fin n)) (chartCoordinates4 k M n q F i) :=
      (polynomial_section_equiv_apply k (ULift.{u, 0} (Fin M ⊕ Fin n)) (chartCoordinates4 k M n q F i)).symm
    rw [comp_app_top_apply, comp_app_top_apply, comp_app_top_apply, e1, e2, e3]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [chartCoordinates_inl, polynomial_section_equiv_X]
      exact coordinate_equation_map_appTop_inl k M n q F _ a
    | inr j =>
      rw [chartCoordinates_inr, polyOfSection_spec]
      exact coordinate_equation_map_appTop_inr k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (coordinate_equation_map_projection k M n q F _).trans hA.symm
  · exact hB

theorem chartMap_smooth_on_basicOpen (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (coordinateEquationMap k M n q F
      ((affineSpaceOverField k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (jacobianDetSection k M n q F s))) := by
  have hOff2 : Smooth (localizationToChartSpec k M n q F s) :=
    graphJacobian_projection_smooth (chartCoordinates4 k M n q F) (chartVarEmbedding.{u} M n q s)
      (chartVarEmbedding_injective M n q s hs)
  rw [chartMap_basicOpen_eq k M n q F s]
  infer_instance

end SchemeGeometry

end
