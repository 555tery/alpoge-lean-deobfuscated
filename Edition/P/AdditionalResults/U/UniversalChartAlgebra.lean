/- Reading edition
Defines the quotient algebra that imposes the relations and sets one coordinate equal to
one, together with its universal lifting property. Builds the universal point and shows
that its morphism factors every chart point.
-/

import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2

noncomputable section

namespace ProjectiveChartRealization

variable {K : Ground2} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev ChartRing3 : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def chartCoordinate4 (i : Fin (r + 1)) : ChartRing3 ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem aeval_chartGens_eq_mk (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (chartCoordinate4 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (chartCoordinate4 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [chartCoordinate4]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem chartGen_self_eq_one : chartCoordinate4 ρ o o = 1 := by
  rw [chartCoordinate4, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem aeval_chartGens_relation_eq_zero (i : κ) : aeval (chartCoordinate4 ρ o) (ρ i) = 0 := by
  rw [aeval_chartGens_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def evalAlgHom5 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : ChartRing3 ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem chartLift_gen (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    evalAlgHom5 x h₁ h (chartCoordinate4 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem chartAlgHom_ext {f g : ChartRing3 ρ o →ₐ[K] R} (h : ∀ i, f (chartCoordinate4 ρ o i) = g (chartCoordinate4 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : AbelianGroupModel K} (T : ProjectiveGroupFunctor ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X))

def IsNatural : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.CoordinateFamily R),
    (ψ S (T.map f P)).toMul.left = specMap2 (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.degreeBound30 o)

def universalChartPoint : T.CoordinateFamily (ChartRing3 ρ o) :=
  (T.exists_point_of_chart_solution ho chartGen_self_eq_one aeval_chartGens_relation_eq_zero).choose

theorem universalChartPoint_coords : T.FieldInequalityAt (universalChartPoint ho) o (chartCoordinate4 ρ o) :=
  (T.exists_point_of_chart_solution ho chartGen_self_eq_one aeval_chartGens_relation_eq_zero).choose_spec

def chartMorphism : Spec (.of (ChartRing3 ρ o)) ⟶ G.X.left :=
  (ψ _ (universalChartPoint ho)).toMul.left

theorem chartMap_comp_structure : chartMorphism ψ ho ≫ G.X.hom = specMap2 (algebraMap K (ChartRing3 ρ o)) :=
  Over.w (ψ _ (universalChartPoint ho)).toMul

variable {ψ}

theorem point_eq_of_morphism_eq {P Q : T.CoordinateFamily R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem point_morphism_factors_chartMap (hψ : IsNatural T ψ) {P : T.CoordinateFamily R} {x} (h : T.FieldInequalityAt P o x) :
    (ψ R P).toMul.left = specMap2 (evalAlgHom5 x (T.pointLift h).1 (T.pointLift h).2 : ChartRing3 ρ o →+* R) ≫ chartMorphism ψ ho := by
  have e : T.map (evalAlgHom5 x (T.pointLift h).1 (T.pointLift h).2) (universalChartPoint ho) = P := by
    refine T.ext (T.mapsTo3 _ (universalChartPoint_coords ho)) ?_
    convert h using 1
    exact funext fun i => chartLift_gen _ _ _ i
  have := hψ _ R (evalAlgHom5 x (T.pointLift h).1 (T.pointLift h).2) (universalChartPoint ho)
  rw [e] at this
  exact this

theorem eq_of_comp_chartMap_eq (hψ : IsNatural T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (ChartRing3 ρ o)))
    (h : g₁ ≫ chartMorphism ψ ho = g₂ ≫ chartMorphism ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (ChartRing3 ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (ChartRing3 ρ o)) = φ₁.comp (algebraMap K (ChartRing3 ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, chartMap_comp_structure] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, specMap2, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : ChartRing3 ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : ChartRing3 ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (universalChartPoint ho) = T.map f₂ (universalChartPoint ho) := by
    refine point_eq_of_morphism_eq (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.mapsTo3 f₁ (universalChartPoint_coords ho)
  have a₂ := T.mapsTo3 f₂ (universalChartPoint_coords ho)
  rw [e] at a₁
  have hx := T.compatible3 a₁ a₂
  simp only [chartGen_self_eq_one, map_one, one_smul] at hx
  have : f₁ = f₂ := chartAlgHom_ext fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end ProjectiveChartRealization

end

end AbelianSetting2.AbelianGroupModel
