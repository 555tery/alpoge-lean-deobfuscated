/- Reading edition
Bounds auxiliary weights and label counts by growth function iterates and constructs a
weighted basis setup satisfying a polynomial size bound.
-/

module
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.W.WeightedSetupAndLatticeReduction
import all P.Arithmetic.W.WeightedSetupAndLatticeReduction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Size
variable {G : ℕ → ℕ} (hG : Good G) {i b g r m : ℕ}
include hG

private theorem mul_add_one_le_iterate (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.add_one_le_iterate_succ (hG.val_prod_le_add hr hm)

private theorem branch_scale_le_iterate (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : etaWeight r m ≤ G^[i + 3] b :=
  hG.scheme_sub_le_sum_pair (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i :=
      i) (by norm_num)) (mul_add_one_le_iterate hG hr hm))

private theorem eta_weight_le_iterate (hm : m ≤ G^[i] b) : firstBranchWeight m ≤ G^[i + 4] b :=
  hG.val_add_le (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (x := 2) (by norm_num))

private theorem chart_degree_mul_le_iterate (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.val_prod_le_add (eight_genus_sub_eight_le_iterate hG hg) (hG.up hm (by omega))

private theorem common_weight_scale_le_iterate (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    branchWeightMultiplier g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.val_add_le (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.val_prod_le_add (chart_degree_mul_le_iterate hG hg hm) (hG.up (mul_add_one_le_iterate hG hr hm) (by omega))
  exact hG.val_add_le (hG.up h₃ (by omega)) hp

private theorem four_mul_weight_scale_le_iterate (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * branchWeightMultiplier g r m ≤ G^[i + 7] b :=
  hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 4) (by norm_num)) (common_weight_scale_le_iterate hG hg hr hm)

private theorem label_weight_le_iterate {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : SetupSectionIndex g Γ r m) : setupSectionWeight t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.le_iterate_add_two_of_le_thousand2 (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (index_le_iterate2 hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.le_iterate_add_two_of_le_thousand2 (i := i + 5) (by norm_num)
  · show etaWeight r m ≤ G^[i + 7] b
    exact hG.up (branch_scale_le_iterate hG hr hm) (by omega)
  · show 4 * branchWeightMultiplier g r m ≤ G^[i + 7] b
    exact four_mul_weight_scale_le_iterate hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (chart_degree_mul_le_iterate hG hg hm)
    fin_cases j
    · show firstBranchWeight m ≤ G^[i + 7] b
      exact hG.up (eta_weight_le_iterate hG hm) (by omega)
    · show firstBranchWeight m + (e.1 + 1) * etaWeight r m ≤ G^[i + 7] b
      exact hG.up (hG.val_add_le (hG.up (eta_weight_le_iterate hG hm) (by omega))
        (hG.val_prod_le_add he (hG.up (branch_scale_le_iterate hG hr hm) (by omega)))) (by omega)
    · show remainingBranchWeight g r m e.1 ≤ G^[i + 7] b
      exact hG.scheme_sub_le_sum_pair (hG.scheme_sub_le_sum_pair (four_mul_weight_scale_le_iterate hG hg hr hm))

private theorem card_label_type_le_iterate {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (SetupSectionIndex g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.natCard_fin_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.natCard_fin_le_iterate (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.card_prod_le_iterate_succ (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.natCard_fin_le_iterate (chart_degree_mul_le_iterate hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.card_prod_le_iterate_succ (hG.up h₃ (by omega)) (hG.card_prod_le_iterate_succ hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.natCard_sum_le_iterate (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.natCard_sum_le_iterate (hG.natCard_unit_le_iterate (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.natCard_sum_le_iterate (hG.natCard_fin_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (WeightedBasisIndex g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.natCard_sum_le_iterate (card_weighted_basis_index_le_iterate hG hg) (hG.up h₂ (by omega))
  exact hG.natCard_sum_le_iterate (hG.up hA (by omega)) hB

end Size
theorem exists_bounded_weighted_basis_setup {G : ℕ → ℕ} (hG : Good G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (coefficientSpace : Type) (_ : Fintype coefficientSpace) (wt : coefficientSpace → ℕ) (weight_pos3 : ∀ t,
        0 < wt t) (sec : Γ → Fin 3 → coefficientSpace)
      (sectionWeight : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → coefficientSpace) (infWeight : ∀ j, wt (inf j) = 40)
      (β : BranchSetup ⟨g, hg, Γ, base, coefficientSpace, wt, weight_pos3, sec, sectionWeight, inf,
          infWeight⟩) (basis : WeightedBasisIndex g → coefficientSpace)
      (basisWeight : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        WeightedBasisSetup.Admissible5 ⟨⟨g, hg, Γ, base, coefficientSpace, wt, weight_pos3, sec, sectionWeight,
            inf, infWeight⟩, β, basis, basisWeight⟩ ∧
        WeightedBasisSetup.PolynomialSizeBound ⟨⟨g, hg, Γ, base, coefficientSpace, wt, weight_pos3, sec,
            sectionWeight, inf, infWeight⟩, β, basis, basisWeight⟩
          (G^[i + 30] b) := by
  classical
  let σ : RectangleRepresentation := ⟨g, hg, Γ, base, SetupSectionIndex g Γ r m, setupSectionWeight,
      setup_section_weight_pos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : BranchSetup σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := branchWeightMultiplier g r m
      eta := .inr (.inr (.inr (.inl ())))
      wtEta := by change etaWeight r m + 1 = _; unfold etaWeight; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      eq_zero_of_large_weight := fun _ _ => rfl
      mid2 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      wtMid := fun _ => rfl
      inner2 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      wtSum := fun _ e => (remaining_weight_lower_bound_and_sum e.2).2 }
  have aux : ∀ l, β.branchLabel l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : WeightedBasisSetup.PolynomialSizeBound ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (card_label_type_le_iterate hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (label_weight_le_iterate hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (mul_add_one_le_iterate hG hr hm') (by omega),
        hG.up (common_weight_scale_le_iterate hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.coefficientSpace, σ.coeffFintype, σ.wt, σ.weight_pos3, σ.s, σ.sectionWeight, σ.inf, σ.infWeight,
      β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (remaining_weight_lower_bound_and_sum e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end ArithmeticCore.FrobeniusProjectiveFiltration
