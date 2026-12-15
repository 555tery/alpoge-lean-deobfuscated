/- Reading edition
Constructs an equivariant bijection between integral model points and geometric points,
then derives good reduction from the existence of a proper group model.
-/

import P.Periods.S.SquareZeroChartsAndTorsionReduction
import P.AdditionalResults.P.PadicEmbeddingPrimesAndValuations

namespace PeriodLatticeRealization

open CategoryTheory AlgebraicGeometry AbelianVarietyGalois AbelianVarietyArithmetic.TorsionInertia MonObj Obj

variable {K : ComplexSubfield} [NumberField K]

noncomputable abbrev valuationSubringOfPlace (w : FinitePlace6 K) : ValuationSubring K := (w.valuation K).valuationSubring

def HasGoodReductionModel (A : AbelianVariety3 K) (w : FinitePlace6 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (valuationSubringOfPlace w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap2 (valuationSubringOfPlace w).subtype)).mapGrp.obj G)

def GoodReductionOfModel : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K), HasGoodReductionModel A w → GoodReduction3 A w

noncomputable def padicValuationSubring {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) : ValuationSubring AlgNumbers :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem mem_padicValuationSubring_iff {p : ℕ} [Fact p.Prime] {e : AlgNumbers →+* PadicAlgCl p} {z : AlgNumbers} : z ∈ padicValuationSubring e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem mem_maximal_ideal_iff_norm_lt_one {p : ℕ} [Fact p.Prime] {e : AlgNumbers →+* PadicAlgCl p} {z : padicValuationSubring e} :
    z ∈ IsLocalRing.maximalIdeal (padicValuationSubring e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem exists_equivariant_point_bijection {O : ValuationSubring K} {A : AbelianVariety3 K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specMap2 O.subtype)).mapGrp.obj G) {R : ValuationSubring AlgNumbers} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K AlgNumbers).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K AlgNumbers) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : AlgNumbers →+* AlgNumbers) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (specOverMap ρ h ≫ x) = specOverMap g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specMap2 O.subtype)
  let κ : (Over.map (specMap2 O.subtype)).obj (spec (algebraMap K AlgNumbers)) ⟶ spec a :=
    Over.homMk (specMap2 R.subtype) ((specMap_comp3 _ _).symm.trans ((congrArg specMapOfRingHom ha).trans (specMap_comp3 _ _)))
  have : IsDominant (specMap2 R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specMap2 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = specMapOfRingHom (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (specMap_comp3 _ _).symm)
      obtain ⟨Q, hQ⟩ := nonempty_lift_int G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := exists_ring_hom_of_spec_hom (Q ≫ G.X.hom)
      have w' : specMapOfRingHom (R.subtype.comp a') = specMapOfRingHom (R.subtype.comp a) := by
        rw [← w, hQ, specMap_comp3, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (specMap_injective2 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ specOverMap ρ h = (Over.map _).map (specOverMap g h') ≫ κ :=
      Over.OverMorphism.ext ((specMap_comp3 _ _).symm.trans ((congrArg specMapOfRingHom e).trans (specMap_comp3 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem good_reduction_of_proper_model : GoodReductionOfModel := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [ActsByResiduePower, pow_one] at hg
  have hw : w = AbelianVarietyArithmetic.ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers)) := by
    ext z
    exact E.above z
  let a : valuationSubringOfPlace w →+* padicValuationSubring E.e := ((algebraMap K AlgNumbers).comp (valuationSubringOfPlace w).subtype).codRestrict _ fun z =>
    (AbelianVarietyArithmetic.ArithmeticAuxiliaries.valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K AlgNumbers))).1 (hw ▸ z.2)
  let ρ : padicValuationSubring E.e →+* padicValuationSubring E.e := ((g.1 : AlgNumbers →+* AlgNumbers).comp (padicValuationSubring E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (mem_padicValuationSubring_iff.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, exists_real_period_pair⟩, nat⟩ := exists_equivariant_point_bijection φ (a := a) rfl
  obtain ⟨x, hx⟩ := exists_real_period_pair P.hom
  have e : j (specOverMap ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (galois_comp_algebra_map g) rfl, hx]
    rfl
  have one := eq_one_of_torsion_reduction_trivial (P := specOverMap ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using mem_maximal_ideal_iff_norm_lt_one.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((specMap_comp3 _ _).symm.trans (congrArg specMapOfRingHom (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (mem_maximal_ideal_iff_norm_lt_one.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end PeriodLatticeRealization
