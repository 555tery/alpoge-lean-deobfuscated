/- Reading edition
Establishes the final height reduction from height scale properties, growth estimates, and
the eighth projective level bound, showing that parameter substitution preserves degree
bounds.
-/

import P.Arithmetic.C.CoefficientParametrizedTowerBound
import P.Arithmetic.T.TangentSystemHeightReductions

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.One.TowerExponentReduction ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Main7.SubstMap (subst)

private theorem total_degree_subst_le {γ ι F : Type} [Field F] (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem tower_exponent_reduction : TowerExponentReduction := by
  intro transferCost hAddLaws gate F _ _ K k L Q s r 𝓛 c x V A J hk hKLe hs hr hK hs' size hApprox hBound hsum hAux
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : importedProjectiveLevelBound (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ towerExponent K k L :=
    (iterate_growth_le_tower hAddLaws l _ _ (le_trans (by omega) (extensionSup_le L K l))).trans
      (tower_mono10 (le_trans (Nat.le_add_right _ 2) (hl ▸ auxiliary_exponent_sum_le2 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40) (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (total_degree_subst_le _ _).trans (size.2.2 i).1) (hl ▸ parameter_product_le_two_pow K k L hKLe) hl.ge le_rfl
    size hApprox
  generalize importedProjectiveLevelBound (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ towerExponent K k L = κ at le hBound ⊢
  have hSurj : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, HasPivotedQuotientProperty x A (Fin.elim0 : Matrix (Fin 0) _ F) q := fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => hApprox.A_inl i j, Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := hSurj i
      simp [Matrix.vecMul, dotProduct, hApprox.A_inl]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [HeightElimination.logHouse, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height2 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (transferCost F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le) (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) hBound) hsum hAux
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective hSurj α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end ArithmeticCore.UniformExplicitBoundsForm
