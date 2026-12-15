/- Reading edition
Computes group products in affine coordinates modulo square-zero ideals, proves torsion
rigidity under reduction, and establishes that inertia fixes
prime-to-residue-characteristic torsion almost everywhere.
-/

import Mathlib.Data.Nat.Prime.Factorial
import P.ExplicitBounds.P.PadicAffineTorsionInvariance

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.FiniteTypeAffineChart G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : specOver4 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def HasChartCoordinates (P : specOver4 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.specMap5 u ≫ C.ι

theorem HasChartCoordinates.comp_algebra_map (h : HasChartCoordinates C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.spec_map_injective (by
    rw [Affine.spec_map_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem HasChartCoordinates.unique2 (h : HasChartCoordinates C P u) (h' : HasChartCoordinates C P v) : u = v :=
  Affine.ring_hom_eq_of_chart_comp_eq C.ι (h.symm.trans h')

theorem HasChartCoordinates.eq (h : HasChartCoordinates C P u) (h' : HasChartCoordinates C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem HasChartCoordinates.map (h : HasChartCoordinates C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    HasChartCoordinates C (specOverMap3 ψ e ≫ P) (ψ.comp u) := by
  change Affine.specMap5 ψ ≫ P.left = _
  rw [Affine.spec_map_comp, Category.assoc]
  exact congrArg _ h

theorem HasChartCoordinates.congr (h : HasChartCoordinates C P u) (e : P = Q) : HasChartCoordinates C Q u := e ▸ h

theorem HasChartCoordinates.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : HasChartCoordinates C
    (specOverMap3 ψ e ≫ P) w)
    (exists_real_period_pair : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, HasChartCoordinates C P u :=
  Affine.factor_through_affine_open C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ exists_real_period_pair]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.specMap5 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem exists_point_of_compatible_coords (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : specOver4 a ⟶ G, HasChartCoordinates C P u :=
  ⟨Over.homMk (Affine.specMap5 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.spec_map_comp, e]
    rfl), rfl⟩

def congruentTriples (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def alternatingTripleHom {J : Ideal R} (hIndexJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : congruentTriples J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -hIndexJ _ (x.2 0) _ (y.2 2) - hIndexJ _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem exists_square_zero_triple_lifts {J : Ideal R} (hIndexJ : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (hWitness : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → congruentTriples J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (congruentTriples J).subtype
  refine ⟨congruentTriples J, inferInstance, π 0, π 1, π 2, alternatingTripleHom hIndexJ,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun hWitness x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => hIndexJ _ (m i) _ (m i))

variable [GrpObj G]

theorem HasChartCoordinates.mul {J : Ideal R} (hIndexJ : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : HasChartCoordinates C (1 : specOver4 a ⟶ G) o)
    (hu : HasChartCoordinates C P u) (hWitness : HasChartCoordinates C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, HasChartCoordinates C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, exists_real_period_pair, nil, hσ, u₀, u₁, secondVolume, v₀, v₁, v₂⟩ := exists_square_zero_triple_lifts hIndexJ
    (hu.comp_algebra_map.trans ho.comp_algebra_map.symm)
      (hWitness.comp_algebra_map.trans ho.comp_algebra_map.symm) hu' hv'
  obtain ⟨P', hP⟩ := exists_point_of_compatible_coords (u := U) rfl
  obtain ⟨Q', hQ⟩ := exists_point_of_compatible_coords k
  have e : ∀ (ψ : S →+* R) {P Q : specOver4 a ⟶ G} {u v}, HasChartCoordinates C P u →
    HasChartCoordinates C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, specOverMap3 ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu hWitness rfl rfl
    exact ⟨hu.comp_algebra_map, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq hWitness]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho hWitness secondVolume v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ secondVolume v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu hWitness (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift exists_real_period_pair nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.unique2 ((hW.map _ s₀).congr e₀), ho.unique2 ((hW.map _ s₁).congr e₁),
    hWitness.unique2 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem HasChartCoordinates.pow {J : Ideal R} (hIndexJ : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : HasChartCoordinates C (1 : specOver4 a ⟶ G) o)
    (hu : HasChartCoordinates C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, HasChartCoordinates C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul hIndexJ hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem eq_one_of_torsion_of_reduction_eq_one [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : specOverMap3 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.exists_finite_affine_chart_cover2 G.hom
  obtain ⟨j, hj⟩ := hC ((1 : specOver4 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, HasChartCoordinates (C j) (1 : specOver4 a ⟶ G) o :=
    Affine.factor_of_closed_point_mem2 _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, HasChartCoordinates (C j) P u :=
    Affine.factor_of_closed_point_mem2 _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.comp_algebra_map.trans ho.comp_algebra_map.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.unique2 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).unique2 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6
namespace Reduction24

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : AlgebraicIntermediateField2} [NumberField K]

noncomputable abbrev valuationSubringAt (w : Place4 K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def HasGoodReduction6 (A : AbelianVariety5 K) (w : Place4 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (valuationSubringAt w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap4 (valuationSubringAt w).subtype)).mapGrp.obj G)

def InertiaFixesTorsionOfGoodReduction : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (w : Place4 K),
  HasGoodReduction6 A w → InertiaFixesTorsion2 A w

noncomputable def padicValuationSubring2 {p : ℕ} [Fact p.Prime] (e : AlgebraicClosureRat →+* PadicAlgCl p) :
    ValuationSubring AlgebraicClosureRat :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem mem_padicValuationSubring_iff2 {p : ℕ} [Fact p.Prime] {e : AlgebraicClosureRat →+* PadicAlgCl p} {z : AlgebraicClosureRat} :
    z ∈ padicValuationSubring2 e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem mem_maximalIdeal_padicValuationSubring_iff {p : ℕ} [Fact p.Prime] {e : AlgebraicClosureRat →+* PadicAlgCl p}
    {z : padicValuationSubring2 e} :
    z ∈ IsLocalRing.maximalIdeal (padicValuationSubring2 e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem exists_reduction_bijection_equivariant {O : ValuationSubring K} {A : AbelianVariety5 K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specMap4 O.subtype)).mapGrp.obj G)
      {R : ValuationSubring AlgebraicClosureRat} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K AlgebraicClosureRat).comp O.subtype) :
    ∃ j : (specOver4 a ⟶ G.X) →* (specOver4 (algebraMap K AlgebraicClosureRat) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : AlgebraicClosureRat →+* AlgebraicClosureRat) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (specOverMap3 ρ h ≫ x) = specOverMap3 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specMap4 O.subtype)
  let κ : (Over.map (specMap4 O.subtype)).obj (specOver4 (algebraMap K AlgebraicClosureRat)) ⟶ specOver4
    a :=
    Over.homMk (specMap4 R.subtype) ((Affine.spec_map_comp _ _).symm.trans
      ((congrArg Affine.specMap5 ha).trans (Affine.spec_map_comp _ _)))
  have : IsDominant (specMap4 R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : specOver4 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specMap4 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.specMap5 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.spec_map_comp _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.extend_point_to_valuation_subring G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.exists_spec_map (Q ≫ G.X.hom)
      have w' : Affine.specMap5 (R.subtype.comp a') = Affine.specMap5 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.spec_map_comp, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.spec_map_injective w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ specOverMap3 ρ h = (Over.map _).map (specOverMap3 g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.spec_map_comp _ _).symm.trans
        ((congrArg Affine.specMap5 e).trans (Affine.spec_map_comp _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem good_reduction_of_proper_model : InertiaFixesTorsionOfGoodReduction := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [IsResiduePowerAction2, pow_one] at hg
  have hw : w = IndexSet.primeOfPadicEmbedding (E.e.comp (algebraMap K AlgebraicClosureRat)) := by
    ext z
    exact E.above z
  let a : valuationSubringAt w →+* padicValuationSubring2 E.e :=
    ((algebraMap K AlgebraicClosureRat).comp (valuationSubringAt w).subtype).codRestrict _ fun z =>
    (IndexSet.val_le_one_iff_norm_le_one (E.e.comp (algebraMap K AlgebraicClosureRat))).1 (hw ▸ z.2)
  let ρ : padicValuationSubring2 E.e →+* padicValuationSubring2 E.e :=
    ((g.1 : AlgebraicClosureRat →+* AlgebraicClosureRat).comp (padicValuationSubring2 E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (mem_padicValuationSubring_iff2.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, exists_real_period_pair⟩, nat⟩ := exists_reduction_bijection_equivariant φ (a := a) rfl
  obtain ⟨x, hx⟩ := exists_real_period_pair P.toOverHom
  have e : j (specOverMap3 ρ hρ ≫ x / x) = (g • P - P).toOverHom := by
    rw [map_div, nat ρ g.1 hρ (fixing_aut_comp_algebra_map g) rfl, hx]
    rfl
  have one := eq_one_of_torsion_of_reduction_eq_one (P := specOverMap3 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using mem_maximalIdeal_padicValuationSubring_iff.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.spec_map_comp _ _).symm.trans
        (congrArg Affine.specMap5 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (mem_maximalIdeal_padicValuationSubring_iff.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6
namespace Reduction24

open NumberField

def InertiaFixesTorsionAlmostEverywhere : Prop := ∀ (K : AlgebraicIntermediateField2) [NumberField K] (X : AbelianVariety5 K),
  (∃ n, ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 X w) ∧
    ∃ S : Finset (Place4 K), ∀ w ∉ S, InertiaFixesTorsion2 X w

theorem dividesInteger_iff_dvd {K : AlgebraicIntermediateField2} {w : Place4 K} (E : PadicEmbeddingAtPlace w) (n : ℕ) :
    dividesInteger w n ↔ E.p ∣ n := by
  rw [dividesInteger, E.above, show ((((n : ℤ) : 𝓞 K) : K) : AlgebraicClosureRat) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) AlgebraicClosureRat) n,
    map_intCast, IndexSet.norm_intCast_eq_padic, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem goodReduction_almost_everywhere : InertiaFixesTorsionAlmostEverywhere := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.eventual_prime_to_p_torsion_invariance K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : Place4 K, ¬ dividesInteger w m.factorial → InertiaFixesTorsion2 X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    Points4.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((dividesInteger_iff_dvd E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (dividesInteger_iff_dvd E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.toOverHom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((dividesInteger_iff_dvd E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end Reduction24

end
