/- Reading edition
Shows that logarithmic form evaluations commute with compatible field extensions and
derives descent of linear combinations up to a natural number multiple.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.L.LogFormConstantRepresentation
public import P.Consequences.D.DerivationRelationsSpecialisation
public import P.Consequences.C.ChartTracesOverConstantField

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial

namespace FormCombinationDescent

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem eval_combination_eq_sum_values (ω : importedLogForms ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.value2 a o z D := by
  simp only [importedLogForms.value2, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem value_map_of_compatible_derivations (ω : importedLogForms ρ) {C L : Type} [Field C] [Field L] [Algebra k C]
    [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.value2 a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.value2 a o y D') := by
  simp only [importedLogForms.value2, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end FormCombinationDescent

theorem log_form_combination_descent : FormCombinationDescent := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam hLamBound
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := FormCombinationDescent.exists_constant_field_representation ω hω hξ hK hC lam hLamBound
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := FormCombinationDescent.exists_descent_of_form_combinations hK q y t fun D i => by
    rw [FormCombinationDescent.eval_combination_eq_sum_values ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.InChart2 o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', coordFunction, hs, hy, hVal2⟩ := FormCombinationDescent.exists_descended_point (C := C) hρ G hx
  refine ⟨s.card, o', coordFunction, hs, hy, fun D D' hDLeftInv i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨Datum2, hDNe⟩ := FieldDerivations.exists_derivation_extension (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.value2 a o' coordFunction D') =
      ∑ a, lam i a • ω.value2 a o' (fun l => algebraMap C (AlgebraicClosure C) (coordFunction l)) Datum2 := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      FormCombinationDescent.value_map_of_compatible_derivations ω _ o' coordFunction D' Datum2 hDNe]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.value2 a o (fun l => σ (x l)) Datum2 =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * Datum2 (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← FormCombinationDescent.eval_combination_eq_sum_values (C := C) ω lam o (fun l => σ (x l)) Datum2 i,
        ← hxD (AlgebraicClosure C) σ Datum2 i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.value2 a o' coordFunction D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have hWitness := fun a => hVal2 (Datum2.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at hWitness
    simp only [hWitness, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, hDNe]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, hDLeftInv]

end ArithmeticResults.LogCotangent2
