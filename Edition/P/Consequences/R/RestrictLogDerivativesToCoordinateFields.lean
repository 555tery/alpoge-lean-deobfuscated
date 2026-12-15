/- Reading edition
Restricts derivations to the coordinate field, verifies compatibility of logarithmic form
evaluations and derives a constant-span condition for derivations annihilating the chosen
vectors.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialBasisReduction
open MvPolynomial

namespace FiltrationGeometry2
variable (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def adjoinCoords (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem adjoin_restrict_coordinates_eq_top (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (adjoinCoords S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem coe_aeval_restrict_coordinates (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (adjoinCoords S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem in_chart_restrict_coordinates {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.InChart2 o ξ) :
    S.ω.InChart2 o (adjoinCoords S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((coe_aeval_restrict_coordinates S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def restrict2 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem coe_restrict_derivation_apply {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (restrict2 S D hD x : Ω) = D x := rfl

theorem coe_value_restrict_coordinates {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.value2 a o (adjoinCoords S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.value2 a o ξ D := by
  simp only [importedLogForms.value2, IntermediateField.coe_sum, IntermediateField.coe_mul, coe_aeval_restrict_coordinates, hD]
  rfl

theorem log_derivative_eq_chart_value {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.Has2 ξ)
    (ho : S.ω.InChart2 o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.logDerivative D P a = S.ω.value2 a o ξ D := by
  rw [ProductCompatibility.logDerivative, importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ hP ho]
  rfl

end FiltrationGeometry2

open FiltrationGeometry2 in
theorem log_derivative_mem_constant_span (hCK : StableDerivationsAndConstants) (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.InChart2 o ξ) (hP : P.Has2 ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.logDerivative D P = e s)
    (hSpanExpansion : ∀ D : Derivation S.E Ω Ω, S.logDerivative D P = ∑ s, S.logDerivative D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.logDerivative D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.logDerivative D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with hKEq
  have hVG := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (adjoinCoords S ξ)
    (in_chart_restrict_coordinates S ho) (adjoin_restrict_coordinates_eq_top S ξ)).1
  obtain ⟨m, f, hf⟩ := hVG
  refine ⟨m, f, fun j => ?_, fun D hD hVanish2 => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [log_derivative_eq_chart_value S hP ho, ← coe_value_restrict_coordinates S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := restrict2 S D hD
    choose basisDerivation hDs using he
    have hwe : ∀ s a, ((S.ω.value2 a o (adjoinCoords S ξ) (restrict2 S (basisDerivation s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (coe_value_restrict_coordinates S (basisDerivation s) _ (fun _ => rfl) a o).trans
        ((log_derivative_eq_chart_value S hP ho (basisDerivation s) a).symm.trans (congrFun (hDs s).2 a))
    have hRestrict10 : PreservesFormImage (fun (D : Derivation S.E K K) a => S.ω.value2 a o (adjoinCoords S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := FieldDerivations.exists_derivation_extension (K := Ω) U
      have hUProp : ∀ b, ((D' (S.ω.value2 b o (adjoinCoords S ξ) U) : K) : Ω) = D (S.logDerivative U' P b) := by
        intro b
        rw [coe_restrict_derivation_apply, coe_value_restrict_coordinates S U' U (fun x => (hU' x).symm) b o, log_derivative_eq_chart_value S hP ho]
      refine ⟨∑ s, D' (S.ω.value2 (σ s) o (adjoinCoords S ξ) U) • restrict2 S (basisDerivation s) (hDs s).1, funext fun a => ?_⟩
      have hLin2 := congrFun (map_sum (ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o (adjoinCoords S ξ))
        (fun s => D' (S.ω.value2 (σ s) o (adjoinCoords S ξ) U) • restrict2 S (basisDerivation s) (hDs s).1) Finset.univ) a
      simp only [map_smul, ExactFormsToStableDerivations.log_form_linear_map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hLin2
      have homogeneous_eq_span_variable_pow := congrFun (hSpanExpansion U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at homogeneous_eq_span_variable_pow
      apply Subtype.ext
      calc ((D' (S.ω.value2 a o (adjoinCoords S ξ) U) : K) : Ω) = D (S.logDerivative U' P a) := hUProp a
        _ = D (∑ s, S.logDerivative U' P (σ s) * e s a) := by rw [homogeneous_eq_span_variable_pow]
        _ = ∑ s, D (S.logDerivative U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, hVanish2, mul_comm]
        _ = _ := by
          beta_reduce
          rw [hLin2, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, hUProp, hwe]
    have hmem := (hf fun a => S.ω.value2 a o (adjoinCoords S ξ) D').1 ⟨D', hRestrict10, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [log_derivative_eq_chart_value S hP ho, ← coe_value_restrict_coordinates S D D' (fun _ => rfl) a o, ← hca]
    rfl

end ArithmeticResults.LogCotangent2.DifferentialBasisReduction
