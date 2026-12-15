/- Reading edition
Uses logarithmic derivatives and bounded integer combinations to produce coordinates of
bounded size for a nonzero multiple of a point, including a transcendence basis.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial ArithmeticCore.V.Vojta

namespace Scaling2

theorem is_algebraic_adjoin_of_alg_of_size3 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize2 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, hHNonneg, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => hHNonneg ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem log_derivative_nsmul (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.RationalPoint2 Ω) (n : ℕ) : S.logDerivative D (n • P) = n • S.logDerivative D P := by
  funext a
  simp only [ProductCompatibility.logDerivative, map_nsmul, Pi.smul_apply]

theorem derivation_eq_zero_of_vanishes_nsmul_coords (S : ProductCompatibility) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.InChart2 o ξ) (hP : P.Has2 ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {compositeMap : Fin (S.r + 1) → Ω} (ho' : S.ω.InChart2 o' compositeMap) (hP' : (R • P).Has2 compositeMap) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (compositeMap l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hWitness : ∀ a, S.logDerivative D (R • P) a = 0 := fun a => by
    rw [ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous a _ hP' ho']
    simp [importedLogForms.value2, hD]
  have hv' : ∀ a, S.ω.value2 a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := hWitness a
    rw [log_derivative_nsmul, Pi.smul_apply, nsmul_eq_mul, ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end Scaling2

open Scaling2 in
theorem exists_bounded_nsmul_with_tr_basis {G : ℕ → ℕ} (hT : QuantitativeInputs G) (hMLe4 : BoundedIntegerPointCombination G) (hG : Good G) (S : ProductCompatibility)
    {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PointOfSize g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (hAct : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (compositeMap : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.PointOfSize (G (G g)) (R • P) o' compositeMap T' ∧ IsTranscendenceBasis S.E (fun t : T' => compositeMap t) ∧
        ∀ l, AlgOfSize2 (G g) (fun t : T => ξ t) (compositeMap l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have hgGrowth : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', compositeMap, ho', hP', hs⟩ := hMLe4 S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using hAct, hP.2.2.2⟩
  have hP'' : (R • P).Has2 compositeMap := by simpa using hP'
  obtain ⟨T', hTProp, hBasisBound3⟩ := S.exists_bounded_transcendence_basis hT.1.2.2.1 hG
    ((S.algebraic_independent_iff_rat _).1 hP.2.2.1) (hcard.trans hgGrowth) compositeMap (hr.trans hgGrowth) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => compositeMap t) := (S.algebraic_independent_iff_rat _).2 hTProp
  refine ⟨o', compositeMap, T', ⟨ho', hP'', hind, hBasisBound3⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_of_independent (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have hVanish2 : ∀ l, D (compositeMap l) = 0 := fun l =>
    FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range fun t : T' => compositeMap t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (is_algebraic_adjoin_of_alg_of_size3 hind (hBasisBound3 l))
  have h1 := hD none
  rw [derivation_eq_zero_of_vanishes_nsmul_coords S hP.1 hP.2.1 hb hR ho' hP'' D hVanish2] at h1
  simp at h1

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
