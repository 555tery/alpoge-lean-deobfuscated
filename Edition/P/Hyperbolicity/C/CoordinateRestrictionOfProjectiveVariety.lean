/- Reading edition
Restricts polynomials and points to a subset of coordinates by zero extension, and shows
that a variety with vanishing outer coordinates is isomorphic to its ratio-coordinate
model while preserving homogeneous vanishing.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.P.ProjectiveFinitenessAssemblies
import P.Hyperbolicity.I.InfiniteProjectiveSetsAndVarieties

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.CoordinateRestriction

section Spread

variable {σ τ : Type} (ι : τ → σ)

def patchState {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def restrictPoly {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (patchState ι X) P

variable {ι}

theorem patchState_apply_embedding {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    patchState ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem patchState_apply_of_not_mem {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    patchState ι y i = 0 := by
  rw [patchState, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem patchState_comp_eq {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : patchState ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact patchState_apply_embedding hι _ j
  · rw [patchState_apply_of_not_mem _ hi, hx i hi]

theorem patchState_smul {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    patchState ι (c • y) = c • patchState ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, patchState_apply_embedding hι]
  · simp only [Pi.smul_apply, patchState_apply_of_not_mem _ hi, smul_zero]

theorem patchState_injective {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (patchState (L := L) ι) := by
  intro y y' h
  funext j
  rw [← patchState_apply_embedding hι y j, ← patchState_apply_embedding hι y' j, h]

theorem aeval_restrictPoly {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (restrictPoly ι P) = aeval (patchState ι y) P := by
  change aeval y (bind₁ (patchState ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [patchState_apply_embedding hι, patchState_apply_embedding hι, aeval_X]
  · rw [patchState_apply_of_not_mem _ hi, patchState_apply_of_not_mem _ hi, map_zero]

theorem isHomogeneous_restrictPoly {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (restrictPoly ι P).IsHomogeneous e := by
  have h := hP.aeval (patchState ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [patchState_apply_embedding hι]
      exact isHomogeneous_X R j
    · rw [patchState_apply_of_not_mem _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [restrictPoly] using h

theorem restrictPoly_rename {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    restrictPoly ι (rename ι G) = G := by
  rw [restrictPoly, aeval_rename]
  have : (patchState ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => patchState_apply_embedding hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : ImportedProjVariety F)

theorem coord_eq_zero_iff_mem_ideal (i : Fin (V.M + 1)) : V.coord2 i = 0 ↔ X i ∈ V.ideal := by
  rw [ImportedProjVariety.coord2, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem aeval_coord_eq_algebra_map_quotient_mk (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coord2 P = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.FracField2]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, ImportedProjVariety.coord2, map_mul, map_mul]

theorem aeval_coord_eq_zero_iff_mem_ideal (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coord2 P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_coord_eq_algebra_map_quotient_mk, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def ratio_const_of_sq_eq : Fin (V.M + 1) → V.FracField2 := fun i => V.coord2 i / V.coord2 (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem coord_ne_zero3 (j : Fin (m + 1)) : V.coord2 (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((coord_eq_zero_iff_mem_ideal V _).1 h)

theorem coord_eq_zero_of_not_mem {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.coord2 i = 0 :=
  (coord_eq_zero_iff_mem_ideal V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem aeval_ratio_eq_zero_iff {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (ratio_const_of_sq_eq V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : ratio_const_of_sq_eq V ι = (V.coord2 (ι 0))⁻¹ • V.coord2 := funext fun i => by
    simp [ratio_const_of_sq_eq, div_eq_inv_mul]
  rw [hr, InfiniteProjectiveSets.aeval_smul_of_is_homogeneous12 hP, mul_eq_zero, aeval_coord_eq_zero_iff_mem_ideal]
  simp [coord_ne_zero3 V hS 0]

def ratioCoords : Fin (m + 1) → V.functionField2 := fun j =>
  ⟨ratio_const_of_sq_eq V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem ratioCoords_val (j : Fin (m + 1)) : (ratioCoords V hS j : V.FracField2) = ratio_const_of_sq_eq V ι (ι j) := rfl

theorem adjoin_ratioCoords_eq_top : IntermediateField.adjoin F (Set.range (ratioCoords V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (ratioCoords V hS)) with hA
  have hle : V.functionField2 ≤ A.map V.functionField2.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨ratioCoords V hS a / ratioCoords V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := coord_ne_zero3 V hS 0
      have hb := coord_ne_zero3 V hS b
      rw [map_div₀]
      change ratio_const_of_sq_eq V ι (ι a) / ratio_const_of_sq_eq V ι (ι b) = _
      simp only [ratio_const_of_sq_eq]
      field_simp
    · rw [coord_eq_zero_of_not_mem V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', hYY⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext hYY] at hy'

abbrev transportModel : ImportedModel F V.functionField2 where
  M := m
  x := ratioCoords V hS
  x_zero := by
    apply Subtype.ext
    rw [ratioCoords_val]
    simp [ratio_const_of_sq_eq, coord_ne_zero3 V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [ratioCoords_val, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (coord_ne_zero3 V hS b) (coord_ne_zero3 V hS 0) h'
  auxProof := adjoin_ratioCoords_eq_top V hS

theorem aeval_restrictPoly_ratio (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (transportModel V hS).x (restrictPoly ι P) : V.functionField2) : V.FracField2) =
      aeval (ratio_const_of_sq_eq V ι) P := by
  have h := congrArg (fun f => f (restrictPoly ι P))
    (MvPolynomial.comp_aeval (f := (transportModel V hS).x) V.functionField2.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (ratio_const_of_sq_eq V ι ∘ ι) (restrictPoly ι P) = _
  rw [aeval_restrictPoly hι, patchState_comp_eq hι]
  intro i hi
  simp [ratio_const_of_sq_eq, coord_eq_zero_of_not_mem V hS hi]

theorem aeval_restrictPoly_eq_zero_iff (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (transportModel V hS).x (restrictPoly ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← aeval_ratio_eq_zero_iff V hS hP, ← aeval_restrictPoly_ratio V hS hι P]
  simp

theorem aeval_transport_eq_zero_iff_rename_mem (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (transportModel V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← aeval_restrictPoly_eq_zero_iff V hS hι hG.rename_isHomogeneous,
    restrictPoly_rename hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem isPoint_of_homogeneous_vanishing {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.IsPoint2 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem point_coord_eq_zero_of_not_mem {x : Fin (V.M + 1) → L} (hx : V.IsPoint2 x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem isPoint_patchState (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : ImportedLogarithmicSpecialAck.IsPointOf2 (transportModel V hS) y) : V.IsPoint2 (patchState ι y) := by
  refine isPoint_of_homogeneous_vanishing V (fun h => hy.1 ?_) fun P e hP hIntegrable2 => ?_
  · funext j
    rw [← patchState_apply_embedding hι y j, h]
    rfl
  · rw [← aeval_restrictPoly hι]
    exact hy.2 _ e (isHomogeneous_restrictPoly hι hP)
      ((aeval_restrictPoly_eq_zero_iff V hS hι hP).2 hIntegrable2)

theorem patchState_comp_point (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.IsPoint2 x) :
    patchState ι (x ∘ ι) = x :=
  patchState_comp_eq hι x fun _ hi => point_coord_eq_zero_of_not_mem V hS hx hi

theorem isPointOf_transportModel_comp (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.IsPoint2 x) :
    ImportedLogarithmicSpecialAck.IsPointOf2 (transportModel V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG hGAtX => ?_⟩
  · rw [← patchState_comp_point V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact patchState_apply_embedding hι _ j
    · exact patchState_apply_of_not_mem _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((aeval_transport_eq_zero_iff_rename_mem V hS hι hG).1 hGAtX)

end Model

end ArithmeticCore.Hyperbolic2.Log2.CoordinateRestriction
