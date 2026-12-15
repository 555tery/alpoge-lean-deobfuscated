/- Reading edition
Defines a bound on chart transcendence degrees, proves attainment for sets containing zero
and establishes translation stability for maximal-degree specialization sets in closed
subgroups.
-/

module
public import P.Consequences.Z.ZariskiDominationUnderSubtractionPart2
public import P.Consequences.T.TranscendenceDegreeOfTranslatedPoints
public import P.Consequences.S.SpecialisationAffineCombinations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
open MvPolynomial importedLogForms
variable (S : ProductCompatibility)

def ChartTrdegBound (A : Set (S.G.RationalPoint2 S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.RationalPoint2 L),
    S.zariskiDominated A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.Has2 y → S.ω.InChart2 b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem exists_maximal_chart_trdeg (A : Set (S.G.RationalPoint2 S.E)) (hA : (0 : S.G.RationalPoint2 S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.RationalPoint2 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.InChart2 b y ∧ W.Has2 y ∧ S.zariskiDominated A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ ChartTrdegBound S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.RationalPoint2 L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.InChart2 b y ∧ W.Has2 y ∧ S.zariskiDominated A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have hPBound3 : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (GenericPointTranslateCover.trdeg_adjoin_le_coord_count S.E y)
  have hNatDegEq : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hWAux5, hd⟩ := hNatDegEq
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, hWAux5, hd, ?_⟩
  intro L' _ _ _ _ W' hExtension14 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((GenericPointTranslateCover.trdeg_adjoin_le_coord_count S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', hExtension14, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hPBound3 _ hP1) hP1

theorem mem_of_specialisation_of_closed {A : Set (S.G.RationalPoint2 S.E)} (hA : ∀ p : S.G.RationalPoint2 S.E, S.zariskiDominated A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.RationalPoint2 K} (hP : S.zariskiDominated A P)
    {p : S.G.RationalPoint2 S.E} (hp : p ∈ S.specialisations P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem specialises_const {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.RationalPoint2 S.E) : p.Specialises2 S.E (S.const L p) :=
  RationalPoint2.specialises_of_common_coordinates (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (RationalPoint2.has_rep p) (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep p))

theorem add_sub_mem_of_maximal_trdeg (H : AddSubgroup (S.G.RationalPoint2 S.E))
    (hH : ∀ p : S.G.RationalPoint2 S.E, S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) p → p ∈ H) {d : ℕ}
    (hd : ChartTrdegBound S (H : Set (S.G.RationalPoint2 S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.RationalPoint2 K} (hDataZ : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.Has2 y) (hb : S.ω.InChart2 b y) (hTrdegGe : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.RationalPoint2 K'}
    (hη : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) η) {z w c : S.G.RationalPoint2 S.E} (hz : z ∈ S.specialisations Z)
    (hw : w ∈ S.specialisations η) (hc : c ∈ S.specialisations η) : z + w - c ∈ S.specialisations Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := mem_of_specialisation_of_closed S hH hη hw
  have hMapEq12 : ∀ t : S.G.RationalPoint2 S.E, S.const S.E t = t := fun t => S.G.map_toAlgHom_self S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K K'
  have hZ' : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (Z + S.const K w) := zariski_dominated_add_const S H hDataZ hwH
  have hX := zariski_dominated_map_sub_map S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).Specialises2 S.E Z := by
    have h1 : (Z + S.const K w).Specialises2 S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.Specialises2 S.E (S.const K w) := RationalPoint2.Specialises2.trans hw (specialises_const S w)
    have := S.G.specialises_sub_map S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with hLiftEq
  have hNonzero : X.1.rep b ≠ 0 := hXZ.ne_zero_of_ne_zero (RationalPoint2.has_rep X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have hXRep2 : X.Has2 ((X.1.rep b)⁻¹ • X.1.rep) := (RationalPoint2.has_rep X).smul (inv_ne_zero hNonzero)
  have hXiAux2 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ hNonzero]
  have hNormalizedChart : S.ω.InChart2 b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, hXiAux2, fun j => hXRep2.satisfies_equations S.homogeneous j⟩
  have hIndep : Z.Specialises2 S.E X :=
    hXZ.reverse_of_trdeg_le hXRep2 hy hXiAux2 hb.2.1 ((hd K₂ X hX b _ hXRep2 hNormalizedChart).trans hTrdegGe)
  have h3 : (Z + S.const K w).Specialises2 S.E (z + w) := by
    have := ProductCompatibility.SpecialisationLemmas.specialises_add_const S hz w
    rwa [hMapEq12] at this
  have h4 := S.G.specialises_sub_map S.homogeneous i i' hi h3 hc
  exact hIndep.trans h4

end ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
