/- Reading edition
Constructs a projective group functor for a torus extension by verifying chart equations,
uniqueness, coordinate changes, compatibility with base change, coverage and openness.
-/

module
public import P.Consequences.T.TorusExtensionHomogeneousEquations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} {E : TorusExtension T t}

def IsDiagonalChart (r t : ℕ) (c : Fin (ambientDimension r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem is_diagonal_chart_iff (c : Fin (ambientDimension r t + 1)) :
    IsDiagonalChart r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [IsDiagonalChart]

namespace ChartData
variable (D : E.ChartData) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (ambientDimension r t + 1)) k}

def FieldInequalityAt {R : Type} [CommRing R] [Algebra k R] (P : E.CoordinateFamily R) (c : Fin (ambientDimension r t + 1))
    (y : Fin (ambientDimension r t + 1) → R) : Prop :=
  (IsDiagonalChart r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.FieldInequalityAt (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.pointLift h⟩ + E.torusElement (.ofMul u) ∧ y = D.liftedCoords3 (index r t c).1 x u

private theorem exists_section_add_torus {R : Type} [CommRing R] [Algebra k R] {P : E.CoordinateFamily R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.FieldInequalityAt (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.pointLift h⟩ + E.torusElement (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.pointLift h⟩) = 0 := by
    rw [map_sub, T.ext (D.sectionBound b R ⟨x, T.pointLift h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem chart_of_section_add_torus {R : Type} [CommRing R] [Algebra k R] {P : E.CoordinateFamily R} {c : Fin (ambientDimension r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : IsDiagonalChart r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.FieldInequalityAt (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.pointLift h⟩ + E.torusElement (.ofMul u)) :
    D.FieldInequalityAt P c (D.liftedCoords3 b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem restrict_coordinates_base {R : Type} [CommRing R] [Algebra k R] {Q : T.CoordinateFamily R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.FieldInequalityAt Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.liftedCoords3 b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [liftedCoords3, Equiv.apply_symm_apply, torus_factor_none, mul_one, D.chartRestriction b R Q x h]

private theorem restrict_coordinates_unit {R : Type} [CommRing R] [Algebra k R] {Q : T.CoordinateFamily R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.FieldInequalityAt Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.liftedCoords3 b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [liftedCoords3, Equiv.apply_symm_apply, D.chartRestriction b R Q x h, (T.pointLift h).1, torusFactor, one_mul]

private theorem restrict_coordinates_change_chart {R : Type} [CommRing R] [Algebra k R] {Q : T.CoordinateFamily R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.FieldInequalityAt Q b x) (hx' : T.FieldInequalityAt Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.pointLift hx⟩ + E.torusElement (.ofMul u) = D.sec b' R ⟨x', T.pointLift hx'⟩ + E.torusElement (.ofMul u')) :
    D.liftedCoords3 b x u = x b' ^ (D.N + 1) • D.liftedCoords3 b' x' u' := by
  have hd : D.sec b R ⟨x, T.pointLift hx⟩ - D.sec b' R ⟨x', T.pointLift hx'⟩ = E.torusElement (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.compatible3 hx hx'
  funext c
  have hp : torusFactor u' (index r t c).2.2 = torusFactor (u' / u) (index r t c).2.2 * torusFactor u (index r t c).2.2 := by
    rw [← torus_factor_mul, div_mul_cancel]
  simp only [liftedCoords3, Pi.smul_apply, smul_eq_mul]
  rw [D.chartCompatibility b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.degreeBound30 j) (hV : D.LiftSatisfies ρ') (hC : D.LiftSurjective ρ')
include hT hV hC

theorem chart_spec {R : Type} [CommRing R] [Algebra k R] {P : E.CoordinateFamily R} {j x} (h : D.FieldInequalityAt P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.pointLift h0).1 (T.pointLift h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.restrict_coordinates_base h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.pointLift h0).1]
  · exact Subsingleton.elim _ _

theorem is_diagonal_chart_of_nontrivial {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.CoordinateFamily R} {j x} (h : D.FieldInequalityAt P j x) :
    IsDiagonalChart r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem exists_point_of_diagonal_chart {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (ambientDimension r t + 1) → R}
    (hj : IsDiagonalChart r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.CoordinateFamily R, D.FieldInequalityAt P j x := by
  obtain ⟨b, rfl⟩ := (is_diagonal_chart_iff j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have hSection : T.FieldInequalityAt (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.torusElement (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.torusElement (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.sectionBound b R _
  exact ⟨_, D.chart_of_section_add_torus (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) hSection rfl⟩

theorem point_unique_of_coords {R : Type} [CommRing R] [Algebra k R] {P Q : E.CoordinateFamily R} {j x} (hP : D.FieldInequalityAt P j x) (hQ : D.FieldInequalityAt Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.restrict_coordinates_base h0 u, D.restrict_coordinates_base h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.restrict_coordinates_unit h0 u, D.restrict_coordinates_unit h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem chart_coords_proportional {R : Type} [CommRing R] [Algebra k R] {P : E.CoordinateFamily R} {i j x y} (hx : D.FieldInequalityAt P j x)
    (hy : D.FieldInequalityAt P i y) : x = x i • y := by
  have hy1 := (D.chart_spec hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.restrict_coordinates_change_chart h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem chart_of_smul {R : Type} [CommRing R] [Algebra k R] {P : E.CoordinateFamily R} {i j x} {u : R} (hi : IsDiagonalChart r t i)
    (hx : D.FieldInequalityAt P j x) (hu : u * x i = 1) : D.FieldInequalityAt P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (is_diagonal_chart_iff i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.liftedCoords3 (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [liftedCoords3, hib, D.none_eq_pow, torus_factor_none, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨hWidthBound, hP1⟩ := D.exists_section_add_torus h1
  rw [D.restrict_coordinates_change_chart h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.chart_of_section_add_torus (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem chart_map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.CoordinateFamily R}
    {j x} (h : D.FieldInequalityAt P j x) : D.FieldInequalityAt (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.FieldInequalityAt (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.mapsTo3 f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.pointLift h1⟩ +
      E.torusElement (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.torusElementMap, D.baseChange5 _ R S f _ ⟨_, T.pointLift h1⟩ fun l => rfl]
  have hc' : IsDiagonalChart r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, torusFactor (fun m => Units.map (f : R →* S) (u m)) ε = f (torusFactor u ε) :=
    torus_factor_map (f : R →+* S) u
  convert D.chart_of_section_add_torus hc' rfl h1 hP1 using 1
  funext c
  simp only [liftedCoords3, map_mul, hu]
  rw [comp_aeval_apply]

theorem exists_chart_of_field {L : Type} [Field L] [Algebra k L] (P : E.CoordinateFamily L) : ∃ j x, D.FieldInequalityAt P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.exists_section_add_torus h0
  exact ⟨_, _, D.chart_of_section_add_torus (Or.inl ((is_diagonal_chart_iff _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem chart_is_open {R : Type} [CommRing R] [Algebra k R] (P : E.CoordinateFamily R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.FieldInequalityAt (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : IsDiagonalChart r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.exists_section_add_torus h0
      exact ⟨_, D.chart_of_section_add_torus (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.exists_section_add_torus h0
      exact ⟨_, D.chart_of_section_add_torus (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.degreeBound30 j) (hV : D.LiftSatisfies ρ') (hC : D.LiftSurjective ρ') : ProjectiveGroupFunctor ρ' where
  CoordinateFamily := E.CoordinateFamily
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  degreeBound30 := IsDiagonalChart r t
  FieldInequalityAt := D.FieldInequalityAt
  pointLift := D.chart_spec hT hV hC
  chartOf2 := D.is_diagonal_chart_of_nontrivial hT hV hC
  exists_point_of_chart_solution := D.exists_point_of_diagonal_chart hT hV hC
  ext := D.point_unique_of_coords hT hV hC
  compatible3 := D.chart_coords_proportional hT hV hC
  smul := D.chart_of_smul hT hV hC
  mapsTo3 := D.chart_map hT hV hC
  cover := D.exists_chart_of_field hT hV hC
  isOpen := D.chart_is_open hT hV hC

end ChartData
end TorusExtension
end ArithmeticResults.LogCotangent2
