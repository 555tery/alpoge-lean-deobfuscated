/- Reading edition
Builds an imported model from each minimal prime of the normalized relation ideal avoiding
the Jacobian determinant, and shows any characteristic zero point killing that prime
factors through the model, yielding finitely many generic realizations.
-/

module
public import P.Vojta.G.GenericPointTangentBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover
open MvPolynomial ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.IntegralDifferentialLift ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Field

variable {S : System} {lead : S.B → S.σ}

theorem generic_data_of_minimal_prime (hl : S.IsCompatibleLead lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((normalizedRelationIdeal S) lead).minimalPrimes) (hΔ : (jacobianMatrix3 S).det ∉ p) :
    (GenericPointData S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  leadValid := hl
  minimal := hp
  detNotMem := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  decomposes y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def modelOfMinimalPrime (hl : S.IsCompatibleLead lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((normalizedRelationIdeal S) lead).minimalPrimes) (hΔ : (jacobianMatrix3 S).det ∉ p) : S.ImportedModel lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (generic_data_of_minimal_prime hl p hp hΔ).transportModel

theorem model_specializes_of_ker_le (hl : S.IsCompatibleLead lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((normalizedRelationIdeal S) lead).minimalPrimes) (hΔ : (jacobianMatrix3 S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (modelOfMinimalPrime hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((modelOfMinimalPrime hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (generic_data_of_minimal_prime hl p hp hΔ).exists_specialization_of_le_ker x hx

end ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover

namespace ArithmeticCore.V.CenteredGaussianCombinations
open MvPolynomial ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.IntegralDifferentialLift ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Field

theorem finite_generic_realizations2 : FiniteImportedModelCover := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((normalizedRelationIdeal S) lead).minimalPrimes ∧ (jacobianMatrix3 S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => modelOfMinimalPrime hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (normalizedRelationIdeal S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [normalizedRelationIdeal, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (aeval_rat_relation S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (jacobianMatrix3 S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (aeval_jacobian_det S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact model_specializes_of_ker_le hl (e j).1 (e j).2.1 (e j).2.2 x hle

end ArithmeticCore.V.CenteredGaussianCombinations
