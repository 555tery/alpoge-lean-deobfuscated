/- Reading edition
Expresses derivations of chart coordinates through log-form values and polynomial
coefficients at a generic point, and uses this to prove the corresponding generic
cotangent statement.
-/

module
public import P.Consequences.S.SpecialisedDerivationFormula

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace DerivePolynomialDerivativeExpansion

theorem derive_coord_eq_sum_value_mul_aeval (S : ProductCompatibility) (hC : ClosedSubgroupFiniteIndexModel)
    {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.IsGenericPoint2 o ζ) (Φ : S.ω.GenericFrame o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hZetaBaseNeZero : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {L : Type} [Field L] [Algebra S.k L] (x : Fin (S.r + 1) → L) (hx : S.ω.InChart2 b x)
    (D : Derivation S.k L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value2 a b x D * aeval x (d a l) := by
  obtain ⟨K₀, _, _, _, _, Z, -, hDataZ⟩ := ProductCompatibility.exists_generic_point_full_closure hC S hgen
  let Ω := AlgebraicClosure L
  let localizationLift2 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := localizationLift2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (localizationLift2.commutes c).symm
  obtain ⟨D₁, hDBound⟩ := FieldDerivations.exists_derivation_extension (E := S.k) (C := L) (K := Ω) D
  have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
    FieldDerivations.derivation_eq_zero_of_isAlgebraic D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
  obtain ⟨derivExt, hImageAux2⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := S.k) (C := S.E) (K := Ω) D₁ hE
  have hc : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap L Ω (x m)) p = algebraMap L Ω (aeval x p) := fun p =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.k L Ω) x p
  have hxOmega2 : S.ω.InChart2 b fun m => algebraMap L Ω (x m) :=
    ⟨hx.1, show algebraMap L Ω (x b) = 1 by rw [hx.2.1, map_one], fun i => by rw [hc, hx.2.2 i, map_zero]⟩
  have key := derivation_coord_eq_sum_of_specialisation S hgen Φ hb hZetaBaseNeZero d hd hDataZ _ hxOmega2 derivExt l
  apply (algebraMap L Ω).injective
  rw [← hDBound, ← hImageAux2, key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [importedLogForms.value2, map_mul, map_sum, hc, hImageAux2, hDBound]

end DerivePolynomialDerivativeExpansion

theorem generic_cotangent_holds : DerivePolynomialDerivativeExpansion := by
  intro hC hDetermined2 k _ _ r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K _ _ o ζ hgen b hb
  classical
  by_cases hZetaBaseNeZero : ζ b = 0
  · refine ⟨fun _ _ => 0, fun L _ _ x hx D l => absurd ?_ (one_ne_zero (α := L))⟩
    obtain ⟨P, hP⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hx.2.2 ⟨b,
        hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
    have h0 := hgen.2.2 L P (X b) 1 (isHomogeneous_X k b) (by simp [hZetaBaseNeZero])
    obtain ⟨u, -, hxu⟩ := (importedLogForms.RationalPoint2.has_rep P).exists_finite_approx_smul hP
    have := congrFun hxu b
    rw [aeval_X] at h0
    rw [Pi.smul_apply, smul_eq_mul, h0, mul_zero, hx.2.1] at this
    exact this
  obtain ⟨Φ⟩ := hDetermined2 k r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K o ζ hgen
  have hreg := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hreg
  choose h hh using hreg
  obtain ⟨lam, hLamBound⟩ := DerivePolynomialDerivativeExpansion.exists_right_inverse_of_linear_independent Φ.independent
  refine ⟨fun a l => ∑ j, C (lam a j) * h j l, fun L _ _ x hx D l => ?_⟩
  have hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
      Φ.D i (ζ l / ζ b) := by
    intro i l
    have e1 : ∀ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (∑ j, C (lam a j) * h j l) =
        ∑ j, algebraMap k K (Φ.e i a * lam a j) * aeval (fun m => ζ m / ζ b) (h j l) := fun a => by
      simp only [map_sum, map_mul, aeval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, hLamBound]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), map_zero, zero_mul]) (by simp)]
    rw [if_pos rfl, map_one, one_mul, hh]
  exact DerivePolynomialDerivativeExpansion.derive_coord_eq_sum_value_mul_aeval
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := homogeneous_eq_span_variable_pow, closed := hClosed4,
      E := AlgebraicClosure k } hC hgen Φ hb hZetaBaseNeZero _ hd x hx D l

end ArithmeticResults.LogCotangent2
