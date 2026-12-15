/- Reading edition
Shows images of algebraic elements stay algebraic and that normalised coordinates of
small-order torsion points are exceptional with growth-controlled size, assembling a
torsion height statement.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecializationOfGroupOperationsAndTorsion
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.G.GenericLiftsPreservingNonvanishing
public import P.Consequences.A.AlgebraicSizeAndCoefficientBounds
public import P.Consequences.C.CountingExceptionalFieldElements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta importedLogForms

namespace TorsionCoordinatesStatement

private theorem alg_of_size_of_exceptional {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : Exceptional2 e fun _ : Unit => x) : AlgOfSize2 e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem exceptional_of_alg_of_size_of_algebraic {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : AlgOfSize2 e y x) (halg : IsAlgebraic ℚ x)
        :
    Exceptional2 e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := GeneratedCotangent2.Vojta.AlgebraicSize.exists_bounded_univariate_relation hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem isAlgebraic_algebraMap2 (S : ProductCompatibility) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem torsion_coord_exceptional {G G' : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hGEstimate : BoundedGenericLift
    G G')
    (hMLe4 : BoundedIntegerPointCombination G) (hRpowLe : SpecialisationSizeBound G) (S : ProductCompatibility)
        {g : ℕ} {θ : S.k} (hA : S.BoundedDataWithUniversalPoint g θ)
        {n : ℕ}
    {u : S.G.RationalPoint2 S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (hUnit : n • u = 0)
    (huy : u.Has2 y) (hyb : y b = 1) (l : Fin (S.r + 1)) : Exceptional2 (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : Size2.QuotientClosure G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hLogEq : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.InChart2 b y := ⟨hA.2.1 b, hyb, fun i => huy.satisfies_equations S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hMG, hξ, -, hbasis, hsize, hspec, hActionAux⟩ :=
    CosetListReduction.exists_bounded_chart_lift hG hGEstimate S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.DataAndLawsOfSize m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraic_independent_iff_rat _).1 hbasis.1
  have hmLeG : m ≤ G m := (hG.lowerTail m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.RationalPoint2 Ω, P.Has2 ξ :=
    RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hCardLeT : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (hLogEq.trans hgm)
  obtain ⟨o₁, z, -, hzSpec10, hzs⟩ := hMLe4 S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using hCardLeT)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at hzSpec10
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.exists_chart_sub_bounded hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := normalized_zero_rep_descends S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have hTransfer26 : S.PointOfSize (G m) (0 : S.G.RationalPoint2 Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => alg_of_size_of_exceptional _ ?_⟩
    refine exceptional_of_alg_of_size_of_algebraic hy (hcs l) ?_
    rw [← he l]
    exact isAlgebraic_algebraMap2 S (e l)
  have hEtaBound : G (G m) ≤ G^[50] m := hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl
  have hgen : ImportedGeneralCase (G (G m)) ξ T y := by
    refine general_case_of_bounded_nonvanishing hspec hbasis.1 fun H hH hNonzero => ?_
    have h := hActionAux (rename some H) ((hH.rename _).mono hEtaBound) (by rw [aeval_rename]; exact hNonzero)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := exists_nsmul_reps_of_specialization S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.specialisations (0 : S.G.RationalPoint2 Ω) := by rw [hUnit]; exact zero_mem_specializations_zero S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := hRpowLe S (G m) Ω Ω (0 : S.G.RationalPoint2 Ω) o₂ c ∅ (by omega) hTransfer26 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' hzSpec10 hzs hloc
  have hLogBound : n • P = 0 := eq_zero_of_specialises_zero S h0
  have halg := is_algebraic_coord_of_torsion S hP hξ hn hLogBound l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have hDenom2 : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    exceptional_of_alg_of_size_of_algebraic hy (hsize l) (by rw [← ht]; exact isAlgebraic_algebraMap2 S t)
  refine ⟨p, hp, hpb.mono ((hG.le_growth_iterate 50 m).trans hMG), ?_⟩
  rw [hDenom2]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end TorsionCoordinatesStatement

open TorsionCoordinatesStatement in
theorem torsion_height_bound_holds : TorsionCoordinatesStatement := by
  intro G G' G'' hIndexJ hJ' hT hGEstimate hMLe4 hRpowLe S g θ hA
  have hG' : Good G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := exists_exceptional_finset_card_le hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.thousand_le_iterate g).trans (hG'.iterate_growth_le_tower (by norm_num) le_rfl))
    exact (hG'.iterate_le_jump h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng hUnit huy hyb l
  exact (hV _).2 (torsion_coord_exceptional hIndexJ.1 hT hGEstimate hMLe4 hRpowLe S hA hn hng hUnit huy hyb l)

end ArithmeticResults.LogCotangent2
