/- Reading edition
Derives the recursive step from regular descent alternatives by controlling successive
state sizes and exceptional bounds through iterated growth estimates.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField MvPolynomial Module ArithmeticCore.V
open StatementData (ht)
open ArithmeticCore.V.Vojta (Good jump2 IteratedLift Bounded2 Exceptional2 SumProductState RegularStateReduction)

private theorem bounded_mono230 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono230 h hb, hz⟩

private theorem sum_product_state_size_mono2 {σ : Type} {S : SumProductState σ} {g g' : ℕ} (h : g ≤ g') (hS : S.Size2 g) : S.Size2 g' :=
  ⟨hS.1.trans h, fun j => bounded_mono230 h (hS.2.1 j), fun i => bounded_mono230 h (hS.2.2 i)⟩

private theorem is_exceptional_point_mono4 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hWitness : Vojta.IsExceptionalPoint g x v) : Vojta.IsExceptionalPoint g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := hWitness
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def doubleGrowthIterate (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem double_growth_iterate_monotone {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : Monotone (doubleGrowthIterate G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [doubleGrowthIterate, Function.iterate_succ_apply']
    exact hG.le_growth_iterate 2 _

private theorem iterate_double_growth_le_jump {G : ℕ → ℕ} (hG : Good G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (doubleGrowthIterate G g i) ≤ jump2 G g := by
  have hrec : G^[99] (doubleGrowthIterate G g (g + 1)) ≤ jump2 G g := by
    refine hG.iterate_growth_bound2 ?_ (hG.le_growth_iterate 99 g) fun j _ => ?_
    · have := hG.add_le_iterate 97 g
      omega
    · simp only [doubleGrowthIterate, Function.iterate_succ_apply']
      exact hG.iterate_growth_le_tower (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.iterate_growth_le_tower le_rfl (double_growth_iterate_monotone hG g hi)).trans hrec

private theorem iterate_double_growth_add_le_jump {G : ℕ → ℕ} (hG : Good G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (doubleGrowthIterate G g i + d) ≤ jump2 G (g + d) := by
  have hrec : G^[99] (doubleGrowthIterate G g (g + 1) + d) ≤ jump2 G (g + d) := by
    refine hG.iterate_growth_bound2 (x := fun j => doubleGrowthIterate G g j + d) ?_ (hG.le_growth_iterate 99 (g + d)) fun j _ => ?_
    · have := hG.add_le_iterate 97 (g + d)
      omega
    · simp only [doubleGrowthIterate, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.le_growth_iterate 2 _)
      exact hG.up (j := 99) (hG.val_add_le h₁ h₂) (by norm_num)
  exact (hG.iterate_growth_le_tower le_rfl (Nat.add_le_add_right (double_growth_iterate_monotone hG g hi) d)).trans hrec

theorem depthIndex : RecursiveStepOfRegularDescent := by
  intro hGrowthAux3 G G' hIndexJ next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan hApprox hNoPair hThetaProductNeZero hc
  have hG := hIndexJ.1
  have hJ' : ∀ b, jump2 G b ≤ G' b := fun b => by simpa using hIndexJ.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have hHeight : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have hAtomCount2 : ∀ i ≤ g + 1, G^[99] (doubleGrowthIterate G g i) ≤ G' g := fun i hi => (iterate_double_growth_le_jump hG hi).trans (hJ' g)
  have hPhiAux2 : ∀ i ≤ g + 1, G (doubleGrowthIterate G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl).trans ((iterate_double_growth_add_le_jump hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.lowerTail (g + d)).le.trans ((hG.le_jump _).trans (hJ' _))
  have fiberSumTensor : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (hHeight _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (hHeight _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : SumProductState σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.Size2 (doubleGrowthIterate G g i) → S₁.FieldInequalityAt c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      Exceptional2 (G' g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧ S'.FieldInequalityAt c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS hApprox le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hStepHyp2 hT₁ hc₁
  have hgi : g ≤ doubleGrowthIterate G g i := double_growth_iterate_monotone hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : doubleGrowthIterate G g (i + 1) = G (G (doubleGrowthIterate G g i)) := by
    simp only [doubleGrowthIterate, Function.iterate_succ_apply']
    rfl
  have hIterLe12 : doubleGrowthIterate G g (i + 1) ≤ G' g :=
    (hG.le_growth_iterate 99 _).trans (hAtomCount2 _ hi1)
  have hIntegrable : G (doubleGrowthIterate G g i) ≤ G' g :=
    (hG.lowerTail (G (doubleGrowthIterate G g i))).le.trans (hnext ▸ hIterLe12)
  have hσ : Fintype.card σ ≤ G (doubleGrowthIterate G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.lowerTail (doubleGrowthIterate G g i)).le
    omega
  have hDefaultLe : parameterBound4 (G (doubleGrowthIterate G g i + d)) F ≤ parameterBound4 (G' (g + d)) F :=
    ((hGrowthAux3 F).2.1 _ _ (hPhiAux2 i (by omega)))
  have hThetaLeM : ((G (doubleGrowthIterate G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hPhiAux2 i (by omega)
  have hStep17 := step (doubleGrowthIterate G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => bounded_mono230 hgi (hρ k)) hS₁ F
    (doubleGrowthIterate G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan hStepHyp2 (is_exceptional_point_mono4 hgi hNoPair) (hDefaultLe.trans hThetaProductNeZero)
    (fun j => by
      obtain ⟨j₀, hjZero⟩ := hc₁ j
      rw [hjZero]
      exact (mul_le_mul_of_nonneg_right hThetaLeM (hHeight _)).trans (hc j₀))
  have hUpper : ∀ (S' : SumProductState σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, hjZero⟩ := hc₁ j₁
    rw [hj₁, hjZero]
    exact fiberSumTensor j₀
  have hsize' : ∀ (S' : SumProductState σ), S'.Size2 (G (G (doubleGrowthIterate G g i))) → S'.Size2 (G' g) := fun S' h =>
    sum_product_state_size_mono2 (hnext ▸ hIterLe12) h
  rcases hStep17 with hE | hE | hR
  · exact Or.inl (exceptional_mono hIntegrable hE)
  · obtain ⟨S', c', hS', hCoordRelation4, hc', hT'⟩ := (next (G (doubleGrowthIterate G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (sum_product_state_size_mono2 (hG.lowerTail _).le hS₁) hStepHyp2).1 hE
    rcases hT' with hlt | ⟨hTEq, hStrictUpper⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', hCoordRelation4, hUpper S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ hStrictUpper) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hCoordRelation4 (hTEq ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, hjZero⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans hjZero⟩
  · obtain ⟨S', c', hS', hCoordRelation4, hc', hlt⟩ := (next (G (doubleGrowthIterate G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (sum_product_state_size_mono2 (hG.lowerTail _).le hS₁) hStepHyp2).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', hCoordRelation4, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, hjZero⟩ := hc₁ j₁
      rw [hj₁, hjZero]
      exact fiberSumTensor j₀
    · exact h

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
