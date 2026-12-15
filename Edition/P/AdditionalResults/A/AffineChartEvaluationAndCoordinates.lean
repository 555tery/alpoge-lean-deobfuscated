/- Reading edition
Establishes how affine section evaluation recovers scheme points, commutes with ring maps,
and characterizes chart membership through invertible coordinate ratios.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def sectionRingHom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem value_eq_section_eval (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : value2 P U s = sectionRingHom h s :=
  dite_eq_left h

theorem value_spec_map (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (specMap2 f ≫ P) ⁻¹ᵁ U ∧ ∀ s, value2 (specMap2 f ≫ P) U s = f (value2 P U s) := by
  have h' : ⊤ ≤ (specMap2 f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap2 f x))
  refine ⟨h', fun s => ?_⟩
  rw [value2, value2, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMap2 f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem spec_map_section_eval_from_spec (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    specMap2 (sectionRingHom h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem value_spec_map_from_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap2 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, value2 (specMap2 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap2 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (spec_map_section_eval_from_spec hU h))
  rw [value_eq_section_eval h]
  exact congrArg (fun f => f.hom s) this

theorem hom_ext_of_affine (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, value2 P U s = value2 Q U s) : P = Q := by
  rw [← spec_map_section_eval_from_spec hU hP, ← spec_map_section_eval_from_spec hU hQ,
    show sectionRingHom hP = sectionRingHom hQ from RingHom.ext fun s => by
    rw [← value_eq_section_eval, ← value_eq_section_eval, e]]

theorem preimage_basic_open_iff_is_unit_value (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (value2 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, value2, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace AbelianVariety2

variable {K : Ground2} {A : AbelianVariety2 K} {m : ℕ} (c : A.importedCharts m)

namespace importedCharts

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem spec_const_eq_fromSpec_comp (j : Fin m) : specMap2 (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def chartEvalHom3 (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem section_eval_comp_const (P : A.RationalPoint2 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (sectionRingHom h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = specMap2 e := Over.w P
  rw [← spec_map_section_eval_from_spec (c.affine j) h, Category.assoc, ← spec_const_eq_fromSpec_comp] at w
  simp only [specMap2] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem value_residue_alg_hom (P : A.RationalPoint2 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    value2 P.left _ (c.chartEvalHom3 j p) = p.eval₂ e fun i => value2 P.left _ (c.ratio j i) := by
  simp only [value_eq_section_eval h, chartEvalHom3, coe_eval₂Hom, eval₂_comp_left, section_eval_comp_const P h]
  rfl

theorem residue_alg_hom_surjective (j : Fin m) : Function.Surjective (c.chartEvalHom3 j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.RationalPoint2 (c.const j) := Over.homMk (c.affine j).fromSpec (c.spec_const_eq_fromSpec_comp j).symm
  have key := value_spec_map_from_spec (c.affine j) (RingHom.id _)
  simp only [specMap2, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem value_ratio_self {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : value2 P _ (c.ratio j j) = 1 := by
  rw [c.ratio_self2, value_eq_section_eval h, map_one]

theorem mem_chart_iff_is_unit_ratio {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (value2 P _ (c.ratio j i)) := by
  rw [← preimage_basic_open_iff_is_unit_value h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem ext_of_chart_ratios {P Q : A.RationalPoint2 e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (hWitness : ∀ i, value2 P.left _ (c.ratio j i) = value2 Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (hom_ext_of_affine (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.residue_alg_hom_surjective j s
  rw [value_residue_alg_hom P hP, value_residue_alg_hom Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext hWitness)

theorem exists_point_of_bounded (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.RationalPoint2 e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, value2 P.left _ s = φ s := by
  refine ⟨Over.homMk (specMap2 φ ≫ (c.affine j).fromSpec) ?_, value_spec_map_from_spec (c.affine j) φ⟩
  change (specMap2 φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = specMap2 e
  rw [Category.assoc, ← spec_const_eq_fromSpec_comp, ← hφ]
  simp [specMap2, Spec.map_comp]

end importedCharts

end AbelianVariety2

end

end AbelianSetting2
