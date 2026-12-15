import RationalAbc.Auxiliary.Calculus
import Mathlib.Algebra.MvPolynomial.Supported
import RationalAbc.Weights.DegreeBound

/-!
# Differentiation preserves downward-closed Witt-coordinate support

Project 11, P.M44334 and P.M59446. Original mathematics:
Alpöge–Anonymous–Claude.

The carry in a Witt sum at level j only uses earlier coordinates of the
same slot. Consequently the expansion of a variable in a downward-closed
set S has all its inner coefficients supported on S. Extend this statement
from variables to the supported subalgebra and take the required coefficient.
The original carry argument is adapted to the existing standalone calculus.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

section Carry

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M59446 · lines 12–12
def earlierCoordinates (u : WittCoordIdx dep) : Set (WittCoordIdx dep) :=
  {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
-- Project 11 · P.M59446 · lines 15–15
def additionCarry (u : WittCoordIdx dep) :
    WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep :=
  expandAtSum p dep K (X u) - C (X u) - X u

-- Project 11 · P.M59446 · lines 17–19
theorem variable_mem_supported {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ MvPolynomial.supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

-- Project 11 · P.M59446 · lines 21–29 · adapted
theorem additionCarry_mem (u : WittCoordIdx dep)
    (A : Subring (WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep))
    (hw : ∀ t ∈ earlierCoordinates u, C (X t) ∈ A)
    (he : ∀ t ∈ earlierCoordinates u, X t ∈ A) : additionCarry p K u ∈ A := by
  have h := carry_mem
    (a := WittVector.map (C : WittCoordinatePolynomial K dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) (wittVariables p dep K u.1.1))
    (b := wittVariables p dep (WittCoordinatePolynomial K dep) u.1.1)
    A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, Coord.coeff_index, Coord.coeff_index, ← Auxiliary.expand_X] at h
  · rw [WittVector.map_coeff, Coord.coeff_lt_depth (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [Coord.coeff_lt_depth (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

-- Project 11 · P.M59446 · lines 31–37
theorem carry_linear_coeff_zero {u v : WittCoordIdx dep} (hv : v ∉ earlierCoordinates u) :
    (additionCarry p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : additionCarry p K u ∈ MvPolynomial.supported (WittCoordinatePolynomial K dep) (earlierCoordinates u) :=
    additionCarry_mem u (MvPolynomial.supported (WittCoordinatePolynomial K dep) (earlierCoordinates u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => variable_mem_supported ht
  by_contra h0
  have hs : Finsupp.single v 1 ∈ (additionCarry p K u).support :=
    MvPolynomial.mem_support_iff.2 h0
  have hv' : v ∈ (additionCarry p K u).vars :=
    (MvPolynomial.mem_vars_iff_mem_support v).2 ⟨_, hs, by simp⟩
  exact hv (MvPolynomial.mem_supported.1 h hv')

-- Project 11 · P.M59446 · lines 39–44
theorem carry_coeff_supported (u : WittCoordIdx dep) (I : WittMultiIndex dep) :
    (additionCarry p K u).coeff I ∈ MvPolynomial.supported K (earlierCoordinates u) := by
  obtain ⟨G, hG⟩ := additionCarry_mem (p := p) u
    (MvPolynomial.map (σ := WittCoordIdx dep) (MvPolynomial.supported K (earlierCoordinates u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, variable_mem_supported ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

-- Project 11 · P.M59446 · lines 46–52
theorem expand_linear_coeff [DecidableEq ι] (u v : WittCoordIdx dep) :
    (expandAtSum p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (additionCarry p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : WittMultiIndex dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [additionCarry, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end Carry

-- Project 11 · P.M00775 · lines 9–10
def ClosedCoordinateSupport {r n : ℕ} (S : Set (WittCoordIdx (constantDepth r n))) : Prop :=
  ∀ v ∈ S, ∀ u : WittCoordIdx (constantDepth r n),
    u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

-- Project 11 · P.M00775 · lines 18–20
def DerivativePreservesClosedSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ)
    (S : Set (WittCoordIdx (constantDepth r n))), ClosedCoordinateSupport S →
    ∀ I, ∀ F ∈ MvPolynomial.supported K S, wittDerivative p K I F ∈ MvPolynomial.supported K S

-- Project 11 · P.M44334 · lines 9–11
private abbrev supportedCoefficients (K : Type) [Field K] {r n : ℕ}
    (S : Set (WittCoordIdx (constantDepth r n))) :
    Subalgebra K (WittCoordinatePolynomial (WittCoordinatePolynomial K (constantDepth r n)) (constantDepth r n)) :=
  (MvPolynomial.mapAlgHom (σ := WittCoordIdx (constantDepth r n)) (MvPolynomial.supported K S).val).range

-- Project 11 · P.M44334 · lines 13–24 · adapted
private theorem expand_variable_supported (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {r n : ℕ} {S : Set (WittCoordIdx (constantDepth r n))}
    (hS : ClosedCoordinateSupport S) {u : WittCoordIdx (constantDepth r n)} (hu : u ∈ S) :
    expandAtSum p (constantDepth r n) K (X u) ∈ supportedCoefficients K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ supportedCoefficients K S := fun t ht =>
    ⟨C ⟨X t, variable_mem_supported ht⟩, by simp⟩
  have hX : ∀ t, (X t : WittCoordinatePolynomial (WittCoordinatePolynomial K (constantDepth r n))
      (constantDepth r n)) ∈ supportedCoefficients K S := fun t => ⟨X t, by simp⟩
  have hc : additionCarry p K u ∈ supportedCoefficients K S :=
    additionCarry_mem u (supportedCoefficients K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : expandAtSum p (constantDepth r n) K (X u) = additionCarry p K u + C (X u) + X u := by
    rw [additionCarry]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

-- Project 11 · P.M44334 · lines 26–34 · adapted
theorem derivative_preserves_closed_support : DerivativePreservesClosedSupport := by
  intro p _ K _ r n S hS I F hF
  have hle : MvPolynomial.supported K S ≤ (supportedCoefficients K S).comap (expandAtSum p (constantDepth r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact expand_variable_supported p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (MvPolynomial.supported K S).val G = expandAtSum p (constantDepth r n) K F := hG
  change ((expandAtSum p (constantDepth r n) K) F).coeff I ∈ MvPolynomial.supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end RationalAbcReading.Elimination
