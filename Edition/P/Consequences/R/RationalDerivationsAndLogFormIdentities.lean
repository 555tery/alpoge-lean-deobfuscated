/- Reading edition
Reinterprets rational derivations as derivations over a number field and transfers
spanning and closedness of logarithmic forms to rational tangent systems.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnEmptyLocus
public import P.Consequences.C.CotangentGeneratorsOnRationalCharts

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial GeneratedCotangent2

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def derivationOverNumberField {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, derivation_algebra_map_number_field, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem derivationOverNumberField_apply {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    derivationOverNumberField (k := k) δ y = δ y := rfl

theorem importedLogForms.tripleForm_span_eq_top (ω : importedLogForms ρ) (homogeneous_eq_span_variable_pow :
    ω.Spanning2) (Z : NormalizedFunctionField k r) (hDataZ : ω.InChart2 Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.tripleForm ω.Interface a (Z.D i)) = ⊤ := by
  by_contra hNonzero
  obtain ⟨f, hfNeZero2, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNonzero)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have hEvalEq6 : ∀ a, Z.tripleForm ω.Interface a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.tripleForm ω.Interface a (∑ i, v i • Z.D i) = f (fun i => Z.tripleForm ω.Interface a (Z.D i)) := by
      rw [hf]
      simp only [NormalizedFunctionField.tripleForm, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have hVanish2 := homogeneous_eq_span_variable_pow Z.K Z.o Z.ξ hDataZ (derivationOverNumberField (∑ i, v i • Z.D i)) fun a => hEvalEq6 a
  have hDeltaNonneg : ∑ i, v i • Z.D i = 0 :=
    derivation_eq_zero_of_generators2 Z.ξ Z.adjoin _ fun l => hVanish2 l
  have hNz2 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v hDeltaNonneg
  exact hfNeZero2 (LinearMap.ext fun w => by simp [hf, hNz2])

theorem importedLogForms.tripleForm_lie_bracket (ω : importedLogForms ρ) (hClosed4 : ω.Closed2) (Z :
    NormalizedFunctionField k r) (hDataZ : ω.InChart2 Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.tripleForm ω.Interface a δ') - δ' (Z.tripleForm ω.Interface a δ) = Z.tripleForm ω.Interface a ⁅δ, δ'⁆ := by
  have h := hClosed4 Z.K Z.o Z.ξ hDataZ a (derivationOverNumberField δ) (derivationOverNumberField δ')
  simpa [importedLogForms.value2, NormalizedFunctionField.tripleForm, Derivation.commutator_apply] using h

end ArithmeticResults.LogCotangent2
