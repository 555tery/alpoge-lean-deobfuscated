/- Reading edition
Defines the chart locus as the image of points whose chart ideal avoids a prime. Proves
the locus is open by using common ring extensions of points, and characterizes when a
point lands inside it.
-/

import P.AdditionalResults.U.UniversalChartAlgebra
import P.AdditionalResults.A.AffineChartEvaluationAndCoordinates

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2 Limits

noncomputable section

namespace ProjectiveChartRealization

variable {K : Ground2} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AbelianGroupModel K}
  {T : ProjectiveGroupFunctor ρ}

section Ideal

variable {R S A L : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L]

def chartIdeal (P : T.CoordinateFamily R) (j : Fin (r + 1)) : Ideal R := (T.isOpen P j).choose

theorem exists_coords_map_iff_ideal_map_top (P : T.CoordinateFamily R) (j : Fin (r + 1)) (f : R →ₐ[K] S) :
    (∃ y, T.FieldInequalityAt (T.map f P) j y) ↔ (chartIdeal P j).map f = ⊤ :=
  (T.isOpen P j).choose_spec S f

theorem exists_coords_iff_chartIdeal_eq_top (P : T.CoordinateFamily R) (j : Fin (r + 1)) : (∃ y, T.FieldInequalityAt P j y) ↔ chartIdeal P j = ⊤ := by
  have h := exists_coords_map_iff_ideal_map_top P j (AlgHom.id K R)
  have e : (chartIdeal P j).map (AlgHom.id K R) = chartIdeal P j :=
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hx) fun x hx => Ideal.mem_map_of_mem _ hx
  rwa [T.map_id, e] at h

theorem ideal_map_eq_top_iff_not_le_ker (φ : R →ₐ[K] L) (I : Ideal R) : I.map φ = ⊤ ↔ ¬ I ≤ RingHom.ker φ := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  rcases (I.map φ).eq_bot_or_top with h | h <;> simp [h]

theorem exists_field_kernel_eq (w : Ideal A) [w.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : A →ₐ[K] L), RingHom.ker φ = w := by
  letI : Algebra K w.ResidueField := ((algebraMap A w.ResidueField).comp (algebraMap K A)).toAlgebra
  exact ⟨w.ResidueField, inferInstance, inferInstance,
    { algebraMap A w.ResidueField with commutes' := fun _ => rfl }, Ideal.ker_algebraMap_residueField w⟩

theorem chartIdeal_not_le_comap_iff {P : T.CoordinateFamily R} {Q : T.CoordinateFamily S} (g : R →ₐ[K] A) (h : S →ₐ[K] A)
    (e : T.map g P = T.map h Q) (j : Fin (r + 1)) (w : Ideal A) [w.IsPrime] :
    ¬ chartIdeal P j ≤ w.comap g ↔ ¬ chartIdeal Q j ≤ w.comap h := by
  obtain ⟨L, _, _, φ, hφ⟩ := exists_field_kernel_eq (K := K) w
  have k : ∀ {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A), RingHom.ker (φ.comp f) = w.comap f := by
    intro B _ _ f
    ext x
    simp [RingHom.mem_ker, ← hφ]
  rw [← k, ← k, ← ideal_map_eq_top_iff_not_le_ker, ← ideal_map_eq_top_iff_not_le_ker, ← exists_coords_map_iff_ideal_map_top, ← exists_coords_map_iff_ideal_map_top,
    ← T.map_map, ← T.map_map, e]

end Ideal

theorem exists_affine_open_point {Z : Scheme} (z : Z) :
    ∃ (V : Z.Opens) (hV : IsAffineOpen V) (w : Spec Γ(Z, V)), hV.fromSpec w = z := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have : z ∈ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    exact hz
  obtain ⟨w, hw⟩ := this
  exact ⟨V, hV', w, hw⟩

theorem preimage_comp_eq_of_spec_comp {k : Type} [CommRing k] {A : CommRingCat} {R S : Type} [CommRing R] [CommRing S]
    (a : Spec A ⟶ Spec (.of R)) (b : Spec A ⟶ Spec (.of S)) (f : k →+* R) (f' : k →+* S)
    (h : a ≫ specMap2 f = b ≫ specMap2 f') : (Spec.preimage a).hom.comp f = (Spec.preimage b).hom.comp f' := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, specMap2, specMap2, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X))

theorem exists_common_extension_of_eq_comp (hψ : IsNatural T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (P : T.CoordinateFamily R) (Q : T.CoordinateFamily S) {Z : Scheme} (f₁ : Z ⟶ Spec (.of R)) (f₂ : Z ⟶ Spec (.of S))
    (hf : f₁ ≫ (ψ R P).toMul.left = f₂ ≫ (ψ S Q).toMul.left) (z : Z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = (f₁ z).asIdeal ∧ w.asIdeal.comap h = (f₂ z).asIdeal := by
  obtain ⟨V, hV, w, hw⟩ := exists_affine_open_point z
  letI : Algebra K Γ(Z, V) := ((Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R)).toAlgebra
  have hab : (hV.fromSpec ≫ f₁) ≫ (ψ R P).toMul.left = (hV.fromSpec ≫ f₂) ≫ (ψ S Q).toMul.left := by
    rw [Category.assoc, Category.assoc, hf]
  have hc : (Spec.preimage (hV.fromSpec ≫ f₂)).hom.comp (algebraMap K S) =
      (Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R) := by
    refine (preimage_comp_eq_of_spec_comp _ _ _ _ ?_).symm
    have e₁ := Over.w (ψ R P).toMul
    have e₂ := Over.w (ψ S Q).toMul
    simp only [Over.mk_hom] at e₁ e₂
    rw [← e₁, ← e₂, ← Category.assoc, hab, Category.assoc]
  let g : R →ₐ[K] Γ(Z, V) := { (Spec.preimage (hV.fromSpec ≫ f₁)).hom with commutes' := fun _ => rfl }
  let h : S →ₐ[K] Γ(Z, V) :=
    { (Spec.preimage (hV.fromSpec ≫ f₂)).hom with commutes' := fun x => congrArg (· x) hc }
  have ga : specMap2 (g : R →+* Γ(Z, V)) = hV.fromSpec ≫ f₁ := Spec.map_preimage _
  have hb : specMap2 (h : S →+* Γ(Z, V)) = hV.fromSpec ≫ f₂ := Spec.map_preimage _
  refine ⟨Γ(Z, V), inferInstance, inferInstance, g, h, w, point_eq_of_morphism_eq (ψ := ψ) ?_, ?_, ?_⟩
  · rw [hψ, hψ, ga, hb, hab]
  · have e : (hV.fromSpec ≫ f₁) w = f₁ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← ga] at e
    exact congrArg PrimeSpectrum.asIdeal e
  · have e : (hV.fromSpec ≫ f₂) w = f₂ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← hb] at e
    exact congrArg PrimeSpectrum.asIdeal e

theorem exists_common_support (hψ : IsNatural T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (P : T.CoordinateFamily R) (Q : T.CoordinateFamily S) (p : Spec (.of R)) (q : Spec (.of S))
    (hpq : (ψ R P).toMul.left p = (ψ S Q).toMul.left q) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = p.asIdeal ∧ w.asIdeal.comap h = q.asIdeal := by
  obtain ⟨z, hLt, hz2⟩ := Scheme.Pullback.exists_preimage_pullback p q hpq
  have := exists_common_extension_of_eq_comp ψ hψ P Q _ _ pullback.condition z
  rwa [hLt, hz2] at this

def chartLocus (j : Fin (r + 1)) : Set G.X.left :=
  {x | ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (P : T.CoordinateFamily R) (p : Spec (.of R)),
    (ψ R P).toMul.left p = x ∧ ¬ chartIdeal P j ≤ p.asIdeal}

variable {ψ}

theorem mem_chartLocus_iff (hψ : IsNatural T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.CoordinateFamily R) (j : Fin (r + 1))
    (p : Spec (.of R)) : (ψ R P).toMul.left p ∈ chartLocus ψ j ↔ ¬ chartIdeal P j ≤ p.asIdeal := by
  refine ⟨fun ⟨S, _, _, Q, q, hq, hQ⟩ => ?_, fun h => ⟨R, _, _, P, p, rfl, h⟩⟩
  obtain ⟨A, _, _, g, h, w, e, hg, hh⟩ := exists_common_support ψ hψ Q P q p hq
  rw [← hg] at hQ
  rw [← hh]
  exact (chartIdeal_not_le_comap_iff g h e j w.asIdeal).1 hQ

def pointOfMorphism {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap2 (algebraMap K R)) : T.CoordinateFamily R :=
  (ψ R).symm (.ofMul (Over.homMk P hP))

theorem morphism_pointOfMorphism {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap2 (algebraMap K R)) : (ψ R (pointOfMorphism (ψ := ψ) P hP)).toMul.left = P := by
  simp [pointOfMorphism]

abbrev algebraOfMorphism {A : CommRingCat} (P : Spec A ⟶ G.X.left) : Algebra K A :=
  (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra

theorem morphism_comp_structure_eq_algebraMap {A : CommRingCat} (P : Spec A ⟶ G.X.left) :
    letI := algebraOfMorphism P
    P ≫ G.X.hom = specMap2 (algebraMap K A) :=
  (Spec.map_preimage _).symm

theorem isOpen_chartLocus (hψ : IsNatural T ψ) (j : Fin (r + 1)) : IsOpen (chartLocus (G := G) ψ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, w, rfl⟩ := exists_affine_open_point x
  letI := algebraOfMorphism hV.fromSpec
  set P : T.CoordinateFamily Γ(G.X.left, V) := pointOfMorphism hV.fromSpec (morphism_comp_structure_eq_algebraMap hV.fromSpec)
  have hP : (ψ _ P).toMul.left = hV.fromSpec := morphism_pointOfMorphism _ _
  refine ⟨hV.fromSpec '' (PrimeSpectrum.zeroLocus (chartIdeal P j : Set Γ(G.X.left, V)))ᶜ, ?_,
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hP]
    exact (mem_chartLocus_iff hψ P j q).2 hq
  · refine ⟨w, ?_, rfl⟩
    rw [← hP] at hx
    exact (mem_chartLocus_iff hψ P j w).1 hx

def chartOpen2 (hψ : IsNatural T ψ) (j : Fin (r + 1)) : G.X.left.Opens := ⟨chartLocus ψ j, isOpen_chartLocus hψ j⟩

theorem preimage_chartOpen_top_iff_coords (hψ : IsNatural T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.CoordinateFamily R)
    (j : Fin (r + 1)) : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ chartOpen2 hψ j ↔ ∃ y, T.FieldInequalityAt P j y := by
  rw [exists_coords_iff_chartIdeal_eq_top]
  constructor
  · intro h
    by_contra hNonzero
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    exact (mem_chartLocus_iff hψ P j ⟨M, hM.isPrime⟩).1 (h (show (⟨M, hM.isPrime⟩ : Spec (.of R)) ∈ ⊤ from trivial)) hle
  · intro h p _
    exact (mem_chartLocus_iff hψ P j p).2 fun hle => p.2.ne_top (top_le_iff.1 (h ▸ hle))

end ProjectiveChartRealization

end

end AbelianSetting2.AbelianGroupModel
