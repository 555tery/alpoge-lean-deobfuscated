/- Reading edition
Proves the universal coefficient polynomials have bounded variable count and controlled
weighted degree, using that homogeneous polynomials in at most n+3 variables of degree at
most n+3 have at most (n+4)^(n+3) monomials.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open MvPolynomial HeightFunctions

private lemma degree_eq_of_mem_support_homogeneous2 {τ F : Type} [Field F] {p : MvPolynomial τ F} {δ : ℕ}
    (h : p.IsHomogeneous δ) {α : τ →₀ ℕ} (hα : α ∈ p.support) : Finsupp.degree α = δ := by
  rw [Finsupp.degree_eq_weight_one]
  exact h (mem_support_iff.mp hα)

private lemma card_support_le_of_homogeneous2 {τ F : Type} [Fintype τ] [Field F] {p : MvPolynomial τ F} {n δ : ℕ}
    (hδ : δ ≤ n + 3) (h : p.IsHomogeneous δ) (hτ : Fintype.card τ ≤ n + 3) :
    Fintype.card p.support ≤ (n + 4) ^ (n + 3) := by
  classical
  have hle : ∀ α : p.support, ∀ l, α.1 l < n + 4 := fun α l => by
    have := Finsupp.le_degree l α.1
    rw [degree_eq_of_mem_support_homogeneous2 h α.2] at this
    omega
  have hinj : Function.Injective fun α : p.support => fun l => (⟨α.1 l, hle α l⟩ : Fin (n + 4)) := by
    intro a b hab
    apply Subtype.ext
    ext l
    have := congrFun hab l
    simpa using this
  calc Fintype.card p.support ≤ Fintype.card (τ → Fin (n + 4)) := Fintype.card_le_of_injective _ hinj
    _ = (n + 4) ^ Fintype.card τ := by simp
    _ ≤ (n + 4) ^ (n + 3) := Nat.pow_le_pow_right (by omega) hτ

private lemma weight_map_domain_inr {κ τ : Type} (α : τ →₀ ℕ) :
    Finsupp.weight (fun l : κ ⊕ τ => (Pi.single l.isLeft 1 : Bool → ℕ)) (Finsupp.mapDomain Sum.inr α) =
      Finsupp.degree α • (Pi.single false 1 : Bool → ℕ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]), Finsupp.sum,
    Finsupp.degree_apply, Finset.sum_smul]
  rfl

private lemma x_inl_mul_monomial_eq {κ τ : Type} (k : κ) (α : τ →₀ ℕ) :
    (X (.inl k) * monomial (Finsupp.mapDomain Sum.inr α) 1 : MvPolynomial (κ ⊕ τ) ℤ) =
      monomial (Finsupp.single (.inl k) 1 + Finsupp.mapDomain Sum.inr α) 1 := by
  rw [X, monomial_mul_monomial, one_mul]

theorem universal_poly_size_bounds : UniversalPolySizeBound := by
  intro n ι τ F _ _ _ ρ hι hτ hρ
  have hsupp : ∀ i, Fintype.card (ρ i).support ≤ (n + 4) ^ (n + 3) := fun i => by
    obtain ⟨δ, hδ, h⟩ := hρ i
    exact card_support_le_of_homogeneous2 hδ h hτ
  have hsize : (n + 4) ^ (n + 3) + (n + 4) ≤ expandedSystemSize n + 1 := by
    unfold expandedSystemSize
    have : (n + 4) ^ (n + 3) ≤ (n + 3) * (n + 4) ^ (n + 3) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨?_, fun i => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sigma]
    have : ∑ i, Fintype.card (ρ i).support ≤ (n + 3) * (n + 4) ^ (n + 3) :=
      calc ∑ i, Fintype.card (ρ i).support ≤ ∑ _i : ι, (n + 4) ^ (n + 3) := Finset.sum_le_sum fun i _ => hsupp i
        _ = Fintype.card ι * (n + 4) ^ (n + 3) := by simp
        _ ≤ (n + 3) * (n + 4) ^ (n + 3) := Nat.mul_le_mul_right _ hι
    unfold expandedSystemSize
    omega
  obtain ⟨δ, hδ, h⟩ := hρ i
  refine ⟨⟨Pi.single true 1 + δ • Pi.single false 1, ?_⟩, ?_, fun β => ?_⟩
  · apply IsWeightedHomogeneous.sum
    intro α _
    refine (isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_monomial _ _ _ ?_)
    rw [weight_map_domain_inr, degree_eq_of_mem_support_homogeneous2 h α.2]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    rw [x_inl_mul_monomial_eq, totalDegree_monomial _ one_ne_zero]
    have hd : (Finsupp.single (Sum.inl ⟨i, α⟩ : (Σ i, (ρ i).support) ⊕ τ) 1 +
        Finsupp.mapDomain Sum.inr α.1).sum (fun _ e => e) = 1 + δ := by
      rw [Finsupp.sum, ← Finsupp.degree_apply, map_add, Finsupp.degree_single, Finsupp.degree_mapDomain,
        degree_eq_of_mem_support_homogeneous2 h α.2]
    rw [hd]
    unfold expandedSystemSize
    omega
  · classical
    unfold universalRelation3
    rw [coeff_sum]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ α : (ρ i).support, ((X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1 :
          MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ).coeff β).natAbs
        ≤ ∑ _α : (ρ i).support, 1 := Finset.sum_le_sum fun α _ => by
          rw [x_inl_mul_monomial_eq, coeff_monomial]
          split_ifs <;> simp
      _ = Fintype.card (ρ i).support := by simp
      _ ≤ expandedSystemSize n := by have := hsupp i; omega

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
