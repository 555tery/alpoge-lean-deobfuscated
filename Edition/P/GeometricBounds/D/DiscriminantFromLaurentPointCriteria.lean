/- Reading edition
Combines series estimates, simple root bounds and integral closure criteria to derive the
discriminant result using polynomial evaluation at algebra points.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.P.PerturbedPoleGenerators
import P.GeometricBounds.U.UnitIdealCharacterCriterion
import P.GeometricBounds.I.IntegralClosureDerivativeCriterion
import P.GeometricBounds.U.UnitIdealElimination

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open PerturbedPoleGenerators



private theorem aeval_pair_mem_subalgebra2 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem character_aeval_pair_eq_eval2 {L T : Type} [Field L] [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem_subalgebra2 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_pair_mem_subalgebra2 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have hWitness : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, hWitness]
  have hWitness : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, hWitness]
  rfl

theorem discriminant_from_point_criteria : DiscriminantFromPointCriteria := by
  intro hS hSR hCAux7 R _ _ g C hg hUpper hC
  set N := (4 * g + 2) ^ 4 with hNSpec
  have hunit : ∀ k : ℕ, 0 < k → k ≤ N → IsUnit (k : R) := by
    intro k hk hkLe
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkLe
    have h : IsUnit ((small g : ℕ) : R) := hUpper
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hgEq2 : 4 * g + 1 ≤ N := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hu : IsUnit ((4 * g + 1 : ℕ) : R) := hunit _ (by omega) hgEq2
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin (N + 1)) (u : Fin (4 * g) → Fin (N + 1)),
      ∃ F, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd C t) (perturbedPoleEven C u) F := fun t u =>
    (hS.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (perturbedPoleOdd_isMonicPole hC t)
      (perturbedPoleEven_isMonicPole hC u)).2.2.2 g C inferInstance hC (perturbedPoleOdd_mem_ring t) (perturbedPoleEven_mem_ring u)
  choose F hF using hrel
  set D : (Fin (4 * g + 1) → Fin (N + 1)) × (Fin (4 * g) → Fin (N + 1)) → R⸨X⸩ := fun l =>
    (↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![perturbedPoleOdd C l.1, perturbedPoleEven C l.2] (MvPolynomial.pderiv 1 (F l.1 l.2))
    with hDDef
  have hD : ∀ l, D l ∈ C.ring := fun l =>
    smul_mem_laurent_subalgebra _ _ (aeval_pair_mem_subalgebra2 _ (perturbedPoleOdd_mem_ring l.1) (perturbedPoleEven_mem_ring l.2) _)
  have hm := isMonicPole_scaled_pderiv_snd (by omega) hu (perturbedPoleOdd_isMonicPole hC 0) (perturbedPoleEven_isMonicPole hC 0) (hF 0 0)
  obtain ⟨r, δ, hδ⟩ := PolynomialElimination.exists_unit_ideal_witnesses hC D hD (0, 0) hm
  refine ⟨r, δ, fun L _ _ ρ => ?_⟩
  have hC' := BaseChange.isStandard_map2 ρ hC
  have hNLe : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit (ρ ((j - i : ℕ) : R)) := (hunit _ (by omega) (by omega)).map ρ
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have : Algebra.FiniteType L (C.map ρ).ring := by
    refine (Subalgebra.fg_iff_finiteType (C.map ρ).ring).1 ⟨((Set.finite_Iic (4 * g + 1)).image (C.map ρ).f).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, ← StandardFiltrationRing.ring_eq_adjoin_initial_segment hC']
  have hF' : ∀ t u, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd (C.map ρ) t) (perturbedPoleEven (C.map ρ) u)
      (MvPolynomial.map ρ (F t u)) := fun t u => by
    rw [← map_perturbedPoleOdd, ← map_perturbedPoleEven]
    exact is_monic_pair_relation_map ρ (hF t u)
  rw [hδ L ρ, UnitIdealCharacterCriterion.ideal_span_eq_top_iff_forall_algHom (L := L),
    IntegralClosureDerivativeCriterion.isIntegrallyClosed_iff_pderiv_ne_zero hSR hCAux7 hC' hg hNLe hgEq2 _ hF']
  refine forall_congr' fun χ => ?_
  have hMapDerivative : ∀ l, (D l).map ρ = ρ (↑hu.unit⁻¹ : R) • MvPolynomial.aeval
      ![perturbedPoleOdd (C.map ρ) l.1, perturbedPoleEven (C.map ρ) l.2] (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    rw [hDDef, BaseChange.map_smul7, map_aeval_bivariate, map_perturbedPoleOdd, map_perturbedPoleEven, MvPolynomial.pderiv_map]
  have key : ∀ l, χ ⟨(D l).map ρ, BaseChange.map_mem_filtration_ring ρ (hD l)⟩ = ρ (↑hu.unit⁻¹ : R) *
      MvPolynomial.eval ![χ ⟨perturbedPoleOdd (C.map ρ) l.1, perturbedPoleOdd_mem_ring l.1⟩, χ ⟨perturbedPoleEven (C.map ρ) l.2, perturbedPoleEven_mem_ring l.2⟩]
        (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2))) := by
    intro l
    have hmem := aeval_pair_mem_subalgebra2 (C.map ρ).ring (perturbedPoleOdd_mem_ring l.1) (perturbedPoleEven_mem_ring l.2)
      (MvPolynomial.pderiv 1 (MvPolynomial.map ρ (F l.1 l.2)))
    have h1 : (⟨(D l).map ρ, BaseChange.map_mem_filtration_ring ρ (hD l)⟩ : (C.map ρ).ring) =
        algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ := by
      apply Subtype.ext
      change (D l).map ρ = (algebraMap L (C.map ρ).ring (ρ (↑hu.unit⁻¹ : R)) * ⟨_, hmem⟩ : (C.map ρ).ring).1
      rw [hMapDerivative l, smul_eq_algebraMap_mul]
      rfl
    rw [h1, map_mul, AlgHom.commutes, character_aeval_pair_eq_eval2]
    rfl
  have hNonzero : ρ (↑hu.unit⁻¹ : R) ≠ 0 := ((Units.isUnit _).map ρ).ne_zero
  simp only [key, ne_eq, mul_eq_zero, hNonzero, false_or, Prod.exists]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
