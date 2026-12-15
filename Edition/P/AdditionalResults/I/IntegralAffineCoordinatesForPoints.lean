/- Reading edition
Establishes uniqueness and Galois compatibility of affine coordinates, constructs formulas
for point quotients, and obtains integral chart coordinates uniformly at sufficiently
large primes.
-/

import P.AdditionalResults.G.GaloisActionOnGeometricPoints
import P.AdditionalResults.A.AffineChartsAndValuationExtensions
import P.AdditionalResults.U.UniformPadicCoordinateEstimates

namespace AbelianVarietyArithmetic.TorsionInertia

open CategoryTheory AlgebraicGeometry MonObj Filter ArithmeticAuxiliaries Algebra.TensorProduct
open scoped TensorProduct
variable {M : ComplexSubfield} {A : AbelianVariety3 M} (C : CoordinateChart A.X.hom)

def RepresentsPoint2 (P : A.PointsOverEmbedding (algebraMap M AlgNumbers)) (w : C.R →ₐ[M] AlgNumbers) : Prop :=
  P.left = specMapOfRingHom (w : C.R →+* AlgNumbers) ≫ C.ι

variable {C} {P P' : A.PointsOverEmbedding (algebraMap M AlgNumbers)} {w w' : C.R →ₐ[M] AlgNumbers}

theorem exists_representative_of_spec_factorization {z : C.R →+* AlgNumbers} (h : P.left = specMapOfRingHom z ≫ C.ι) :
    ∃ w, RepresentsPoint2 C P w ∧ ∀ a, w a = z a := by
  have h1 : specMapOfRingHom (z.comp (algebraMap M C.R)) = specMapOfRingHom (algebraMap M AlgNumbers) := by
    rw [specMap_comp3, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (specMap_injective2 h1)⟩, h, fun _ => rfl⟩

theorem RepresentsPoint2.uniqueness2 (h : RepresentsPoint2 C P w) (h' : RepresentsPoint2 C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (ringHom_eq_of_chart_comp_eq C.ι (h.symm.trans h'))

theorem RepresentsPoint2.eq (h : RepresentsPoint2 C P w) (h' : RepresentsPoint2 C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem RepresentsPoint2.act2 (h : RepresentsPoint2 C P w) (ψ : Invariant2 (Set.range (algebraMap M AlgNumbers))) :
    ∃ w', RepresentsPoint2 C (GeometricPointAction.act2 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_representative_of_spec_factorization (P := GeometricPointAction.act2 A ψ P) (z := (ψ.1 : AlgNumbers →+* AlgNumbers).comp (w : C.R →+* AlgNumbers)) (by
    rw [specMap_comp3, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_identity_chart {J : Type} (C : J → CoordinateChart A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = specMapOfRingHom ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, factor_of_closed_point_mem (C j).ι _ hj⟩

theorem exists_div_coordinate_formulas (C C₀ : CoordinateChart A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = specMapOfRingHom ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] AlgNumbers, productMap w w f = 1) ∧ ∀ P P' w w', RepresentsPoint2 C P w → RepresentsPoint2 C P' w' →
        productMap w w' f ≠ 0 → ∃ u, RepresentsPoint2 C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (specMapOfRingHom (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (specMapOfRingHom φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← specMap_comp3]
      exact congrArg specMapOfRingHom φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (specMapOfRingHom (algebraMap M T)) ⟶ Over.mk (specMapOfRingHom (algebraMap M S))) := fun φ =>
    Over.homMk (specMapOfRingHom φ.toRingHom) ((specMap_comp3 _ _).symm.trans (congrArg specMapOfRingHom φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      specMapOfRingHom φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (specMap_comp3 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_of_quotient_range (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := exists_principal_open_fractions C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 AlgNumbers (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, hzNe13, h7⟩ := exists_representative_of_spec_factorization h4
    exact ⟨u, hzNe13, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem exists_identity_coordinates {C₀ : CoordinateChart A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = specMapOfRingHom ε ≫ C₀.ι) :
    ∃ o, RepresentsPoint2 C₀ 1 o ∧ ∀ a, o a = algebraMap M AlgNumbers (ε a) :=
  exists_representative_of_spec_factorization (P := 1) (C := C₀) (z := (algebraMap M AlgNumbers).comp ε) (by
    rw [specMap_comp3, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem eventually_exists_integral_chart {J : Type} [Finite J] (C : J → CoordinateChart A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : ForLargePrimes fun _ _ e => ∀ P : A.PointsOverEmbedding (algebraMap M AlgNumbers),
      ∃ j w, RepresentsPoint2 (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [ForLargePrimes, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint AlgNumbers))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] AlgNumbers, i n = i₀ → RepresentsPoint2 (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := factor_of_closed_point_mem (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_representative_of_spec_factorization hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := factor_of_closed_point_mem (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_representative_of_spec_factorization hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) AlgNumbers :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* AlgNumbers))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → AlgNumbers) : Germ _ AlgNumbers) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) AlgNumbers) :=
    { carrier := {y | ∃ v : ℕ → AlgNumbers, (v : Germ _ AlgNumbers) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using val_add_le k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_norm_base_le_one c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := nonempty_lift_int A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (specMapOfRingHom z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← specMap_comp3]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, hQEq⟩ := factor_of_closed_point_mem (C j).ι Q hj
  rw [hQEq, ← Category.assoc, ← specMap_comp3] at hQ
  obtain ⟨f, h3, h4⟩ := exists_basicOpen_subset
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := exists_principal_open_fractions (C j).ι (C i₀).ι f h4
  have hzNe13 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, hValEq⟩ := h5 _ z hzNe13
  obtain rfl := ringHom_eq_of_chart_comp_eq _ (hQ.symm.trans h7)
  choose y hRel25 y2 using fun l => (v ((C j).x l)).2
  have hEventEq : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (hRel25 l)).trans (hValEq ((C j).x l)))
  have hEventNeZero : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => hzNe13 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨hN0, hAuxN⟩, hLowerN, hGrowthN⟩ :=
    ((h0.and hEventNeZero).and ((eventually_all.2 hEventEq).and (eventually_all.2 y2))).exists
  obtain ⟨u, hDiffMem, hUSpec⟩ := h5 AlgNumbers (w n : (C i₀).R →+* AlgNumbers) hAuxN
  obtain ⟨u', hFactor, hAlgHom⟩ := exists_representative_of_spec_factorization ((hw n hN0).trans hDiffMem)
  refine hP n j u' ⟨hFactor, fun l => ?_⟩
  rw [hAlgHom, mul_right_cancel₀ (pow_ne_zero _ hAuxN) ((hUSpec _).trans (hLowerN l).symm)]
  exact hGrowthN l

end AbelianVarietyArithmetic.TorsionInertia
