import RationalAbc.Elimination.WittCharacterCoefficients
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Lifting a finite operator family to commutative coefficients

Project 11, P.M21505:52–65 and P.M62172:69–81,95–104.
Original mathematics: Alpöge–Anonymous–Claude.

The coefficient-lifting lemma is independent of the representation law.
For a pairwise commuting finite coefficient family in a possibly
noncommutative algebra, the generated subalgebra is commutative and
contains a polynomial with the required coefficients. If that
polynomial satisfies the Witt multiplicativity law, its Frobenius
coefficient shift transports to the original algebra.

The representation law and the finite-support construction for the
actual derivative operators remain separate obligations.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {ι : Type} {dep : ι → ℕ} {E : Type} [Ring E]

-- Project 11 · P.M21505 · lines 52–65
theorem lift_finite_witt_coefficients {A : Type} [CommRing A]
    (t : WittMultiIndex dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : WittCoordinatePolynomial A dep, T.support ⊆ t.support ∧
      ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) :
      WittCoordinatePolynomial A dep).coeff I) = t I := fun I => by
    rw [MvPolynomial.coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 =>
    MvPolynomial.mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

-- Adapted from P.M62172:69–81. Only the commuting coefficient lift is asserted.
theorem commuting_witt_coefficients_lift (K : Type) [Field K] [Algebra K E]
    (t : WittMultiIndex dep →₀ E) (hcommute : ∀ I J, Commute (t I) (t J)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
        T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact hcommute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := lift_finite_witt_coefficients t (f : A →+* E) hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  exact ⟨A, inferInstance, inferInstance, f, T, hf, hs, hT⟩

-- Adapted from the coefficient transport in P.M62172:95–104.
theorem transport_witt_frobenius_shift {p : ℕ} [Fact p.Prime]
    [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep} (hT : WittMultiplicativePolynomial p T)
    (hp : (p : A) = 0) (f : A →+* E)
    (t : WittMultiIndex dep → E) (ht : ∀ I, f (T.coeff I) = t I)
    (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    t (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      t (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  have h := congrArg f (hT.coeff_frobenius_shift hp l i s hi)
  rw [map_pow, ht, ht] at h
  exact h

end RationalAbcReading.Elimination
