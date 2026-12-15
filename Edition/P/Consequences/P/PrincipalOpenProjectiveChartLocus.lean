/- Reading edition
Uses localization to construct an ideal detecting when a projective group point admits
coordinates in a specified chart where a given polynomial evaluates to a unit.
-/

module
public import P.Consequences.P.ProjectiveGroupFunctorCotangentCriteria
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace ProjectiveGroupFunctor
variable (T : ProjectiveGroupFunctor ρ)

private theorem chart_coords_unique2 {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R} {j : Fin (r + 1)}
    {x y : Fin (r + 1) → R} (hx : T.FieldInequalityAt P j x) (hy : T.FieldInequalityAt P j y) : x = y := by
  have h := T.compatible3 hx hy
  rwa [(T.pointLift hx).1, one_smul] at h

private theorem chart_coords_map_comp {R S S' : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) (g : S →ₐ[k] S') {P : T.CoordinateFamily R} {j : Fin (r + 1)}
    {x : Fin (r + 1) → S} (h : T.FieldInequalityAt (T.map f P) j x) : T.FieldInequalityAt (T.map (g.comp f) P) j fun l => g (x l) := by
  rw [← T.map_map]
  exact T.mapsTo3 g h

private def HasUnitChartEvaluation {R : Type} [CommRing R] [Algebra k R] (P : T.CoordinateFamily R) (b : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1)) k) {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) : Prop :=
  ∃ x, T.FieldInequalityAt (T.map f P) b x ∧ IsUnit (aeval x q)

end ProjectiveGroupFunctor

private theorem isUnit_atPrime_iff_notMem {S : Type} [CommRing S] [Algebra k S] (m : Ideal S) [m.IsMaximal] (s : S) :
    IsUnit (IsScalarTower.toAlgHom k S (Localization.AtPrime m) s) ↔ s ∉ m := by
  rw [IsScalarTower.coe_toAlgHom', IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s]
  rfl

private theorem map_atPrime_ne_top_of_mapsTo {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (m : Ideal S) [m.IsMaximal] (f : R →ₐ[k] S) (J : Ideal R) (hIndexJ : ∀ a ∈ J, f a ∈ m) :
    J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≠ ⊤ := by
  intro h
  have hle : J.map ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, AlgHom.comp_apply,
      isUnit_atPrime_iff_notMem (k := k) m]
    exact not_not.2 (hIndexJ a ha)
  rw [h, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle

private theorem exists_away_lift_of_isUnit {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (a : R)
    (f : R →ₐ[k] S) (ha : IsUnit (f a)) :
    ∃ g : Localization.Away a →ₐ[k] S, g.comp (IsScalarTower.toAlgHom k R (Localization.Away a)) = f := by
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := f) ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    simpa using ha.pow n
  · refine AlgHom.ext fun x => ?_
    simp [IsLocalization.lift_eq]

private theorem isUnit_image_iff_numerator {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {a : R}
    {z : Localization.Away a} {d r' : R} (hd : d ∈ Submonoid.powers a)
    (hz : z * algebraMap R (Localization.Away a) d = algebraMap R (Localization.Away a) r')
    (g : Localization.Away a →ₐ[k] S) :
    IsUnit (g z) ↔ IsUnit (g (algebraMap R (Localization.Away a) r')) := by
  have hu : IsUnit (g (algebraMap R (Localization.Away a) d)) :=
    (IsLocalization.map_units (Localization.Away a) (⟨d, hd⟩ : Submonoid.powers a)).map g
  rw [← hz, map_mul, IsUnit.mul_iff]
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

theorem ProjectiveGroupFunctor.exists_ideal_unit_chart_evaluation (T : ProjectiveGroupFunctor ρ) {R : Type} [CommRing R] [Algebra k R]
    (P : T.CoordinateFamily R) (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      (∃ x, T.FieldInequalityAt (T.map f P) b x ∧ IsUnit (aeval x q)) ↔ I.map f = ⊤ := by
  obtain ⟨box2, hINeBot⟩ := T.isOpen P b
  refine ⟨Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
    T.HasUnitChartEvaluation P b q f}, fun S _ _ f => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, hxq⟩
    by_contra hNonzero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    have hMapTop : box2.map f = ⊤ := (hINeBot S f).1 ⟨x, hx⟩
    obtain ⟨a₀, ha₀, hAZeroProp⟩ : ∃ a₀ ∈ box2, f a₀ ∉ m := by
      by_contra! H
      have hMapLe4 : box2.map f ≤ m := Ideal.map_le_iff_le_comap.2 fun a ha => H a ha
      rw [hMapTop, top_le_iff] at hMapLe4
      exact hm.ne_top hMapLe4
    have hf₀ : IsUnit (IsScalarTower.toAlgHom k R (Localization.Away a₀) a₀) :=
      IsLocalization.Away.algebraMap_isUnit a₀
    obtain ⟨x₀, hx₀⟩ := (hINeBot _ (IsScalarTower.toAlgHom k R (Localization.Away a₀))).2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha₀) hf₀)
    obtain ⟨⟨r₀, d, hd⟩, hz⟩ := IsLocalization.surj (Submonoid.powers a₀) (aeval x₀ q)
    have key : ∀ (S' : Type) [CommRing S'] [Algebra k S'] (f' : R →ₐ[k] S')
        (h : Localization.Away a₀ →ₐ[k] S'), h.comp (IsScalarTower.toAlgHom k R (Localization.Away a₀)) = f' →
        T.FieldInequalityAt (T.map f' P) b (fun l => h (x₀ l)) ∧
          (IsUnit (aeval (fun l => h (x₀ l)) q) ↔ IsUnit (f' r₀)) := by
      intro S' _ _ f' h hh
      subst hh
      refine ⟨T.chart_coords_map_comp _ h hx₀, ?_⟩
      rw [← comp_aeval_apply]
      exact isUnit_image_iff_numerator hd hz h
    have hGood : a₀ * r₀ ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f a) →
        T.HasUnitChartEvaluation P b q f} := by
      intro S' _ _ f' hu
      rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨h, hh⟩ := exists_away_lift_of_isUnit a₀ f' hu.1
      exact ⟨_, (key S' f' h hh).1, (key S' f' h hh).2.2 hu.2⟩
    haveI := hm
    obtain ⟨h, hh⟩ := exists_away_lift_of_isUnit a₀ ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f)
      ((isUnit_atPrime_iff_notMem (k := k) m _).2 hAZeroProp)
    obtain ⟨hat, hiff⟩ := key _ _ h hh
    have hRewrite5 := T.chart_coords_unique2 hat (T.chart_coords_map_comp f _ hx)
    have hr₀ := hiff.1 (by rw [hRewrite5, ← comp_aeval_apply]; exact hxq.map _)
    have hmem : f (a₀ * r₀) ∈ m := hle (Ideal.mem_map_of_mem f (Ideal.subset_span hGood))
    rw [map_mul] at hmem
    exact (hm.isPrime.mem_or_mem hmem).elim hAZeroProp ((isUnit_atPrime_iff_notMem (k := k) m _).1 hr₀)
  · have loc : ∀ (m : Ideal S) [m.IsMaximal],
        T.HasUnitChartEvaluation P b q ((IsScalarTower.toAlgHom k S (Localization.AtPrime m)).comp f) := by
      intro m hm
      obtain ⟨a, ha, ham⟩ : ∃ a ∈ {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
          IsUnit (f a) → T.HasUnitChartEvaluation P b q f}, f a ∉ m := by
        by_contra! H
        have hle : (Ideal.span {a | ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
            IsUnit (f a) → T.HasUnitChartEvaluation P b q f}).map f ≤ m :=
          Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun a ha => H a ha)
        rw [h, top_le_iff] at hle
        exact hm.ne_top hle
      exact ha _ _ ((isUnit_atPrime_iff_notMem (k := k) m _).2 ham)
    obtain ⟨x, hx⟩ : ∃ x, T.FieldInequalityAt (T.map f P) b x := by
      refine (hINeBot S f).2 (by_contra fun hNonzero => ?_)
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNonzero
      haveI := hm
      obtain ⟨y, hy, -⟩ := loc m
      exact map_atPrime_ne_top_of_mapsTo m f box2 (fun a ha => hle (Ideal.mem_map_of_mem f ha)) ((hINeBot _ _).1 ⟨y, hy⟩)
    refine ⟨x, hx, by_contra fun hUnit => ?_⟩
    obtain ⟨m, hm, hqm⟩ := exists_max_ideal_of_mem_nonunits hUnit
    haveI := hm
    obtain ⟨y, hy, hBnd⟩ := loc m
    rw [T.chart_coords_unique2 hy (T.chart_coords_map_comp f _ hx), ← comp_aeval_apply] at hBnd
    exact (isUnit_atPrime_iff_notMem (k := k) m _).1 hBnd hqm

end ArithmeticResults.LogCotangent2
