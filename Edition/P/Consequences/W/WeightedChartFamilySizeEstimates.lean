/- Reading edition
Bounds the sizes of chart coordinates, logarithmic Jacobians, minors and auxiliary
evaluation sets, establishing quantitative bounds for the associated pair and rational
expressions.
-/

module
public import P.Consequences.W.WeightedChartFamiliesAndCoordinatePairs
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : WeightedCopyFamily r p γ K)

def stageSizeBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev ChartChoice : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def exceptionalValues (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.ChartChoice => ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def normalizedPairCoords (hX : X.satisfiesStageHypotheses g) (shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.pair2 hX shiftDerivation).n + 1) → (X.pair2 hX shiftDerivation).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev independentParameters (hX : X.satisfiesStageHypotheses g) : IndependentParameterField := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem v_eq_W_sum_map (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem card_independent_indices_le (hX : X.satisfiesStageHypotheses g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem card_derivation_indices_le (hX : X.satisfiesStageHypotheses g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem card_ambient_indices_le (hX : X.satisfiesStageHypotheses g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem alg_of_size_iterate_mono (hG : Good G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : AlgOfSize2 (G^[i] g) X.v x) : AlgOfSize2 (G^[j] g) X.v x :=
  AlgOfSize2.mono (hG.iterate_growth_le_tower hij le_rfl) h

private theorem alg_of_size_ambient_coord (hG : Good G) (hX : X.satisfiesStageHypotheses g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    AlgOfSize2 (G^[k] g) X.v (X.W i) :=
  alg_of_size_iterate_mono hG (Nat.zero_le k) (hX.size i)

private theorem alg_of_size_int_cast (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize2 (G^[1] g) X.v (m : K) :=
  (hL.1 (independentParameters hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem alg_of_size_zero_or_one (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) {x : K} (hx : x = 0 ∨ x = 1) :
    AlgOfSize2 (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using alg_of_size_int_cast hL hX 0 (by simp)
  · simpa using alg_of_size_int_cast hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem alg_of_size_add_mul_inv (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) {k : ℕ} {x y : K}
    (hx : AlgOfSize2 (G^[k] g) X.v x) (hy : AlgOfSize2 (G^[k] g) X.v y) :
    AlgOfSize2 (G^[k + 1] g) X.v (x + y) ∧ AlgOfSize2 (G^[k + 1] g) X.v (x * y) ∧
      AlgOfSize2 (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (independentParameters hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem alg_of_size_det (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, AlgOfSize2 (G^[k] g) X.v (M i j)) : AlgOfSize2 (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (independentParameters hX) _ ι).2 M (hc.trans (hG.le_growth_iterate k g)) hM

private theorem alg_of_size_of_quot (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, AlgOfSize2 (G^[k] g) X.v (w l)) (hx : QuotOfSize2 (G^[k] g) w x) :
    AlgOfSize2 (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (independentParameters hX) _ ι).1 w x hw hx

private theorem alg_of_size_derivation (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize2 (G^[k] g) X.v x) : AlgOfSize2 (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.le_growth_iterate k g
  have hGraded14 : (independentParameters hX).StructuralData (G^[k] g) fun a => D ((independentParameters hX).y a) :=
    ⟨(card_independent_indices_le hX).trans hg, (card_independent_indices_le hX).trans hg,
      fun a => alg_of_size_iterate_mono hG hk (alg_of_size_zero_or_one hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (independentParameters hX) _ D x hGraded14 hx

private theorem derivation_coord_zero_or_one (hX : X.satisfiesStageHypotheses g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.coord5 t') = 0 ∨ X.D t (X.coord5 t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem basis_coord_zero_or_one (hX : X.satisfiesStageHypotheses g) {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hSelection6 : X.IsAdaptedDerivationBasis shiftDerivation)
    (a c : X.U ⊕ X.T) : shiftDerivation a (X.v c) = 0 ∨ shiftDerivation a (X.v c) = 1 := by
  rcases a with j | t
  · rw [hSelection6.1 j c]
    split_ifs <;> simp
  · rw [hSelection6.2 t]
    exact derivation_coord_zero_or_one hX t c

private theorem alg_of_size_ratio (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (b l : Fin (r + 1)) :
    AlgOfSize2 (G^[2] g) X.v (X.ratio_const_of_sq_eq b l) := by
  have hb : AlgOfSize2 (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (alg_of_size_add_mul_inv hL hX (alg_of_size_ambient_coord hG hX 0 (.inr b)) (alg_of_size_ambient_coord hG hX 0 (.inr b))).2.2
  rw [ratio_const_of_sq_eq, div_eq_mul_inv]
  exact (alg_of_size_add_mul_inv hL hX (alg_of_size_ambient_coord hG hX 1 (.inr l)) hb).2.1

private theorem alg_of_size_shifted_ratio (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : AlgOfSize2 (G^[3] g) X.v (X.shiftedRatio3 b ε l) := by
  have h1 : AlgOfSize2 (G^[2] g) X.v 1 :=
    alg_of_size_iterate_mono hG (show 1 ≤ 2 by norm_num) (alg_of_size_zero_or_one hL hX (Or.inr rfl))
  unfold shiftedRatio3
  split_ifs
  · exact (alg_of_size_add_mul_inv hL hX h1 (alg_of_size_ratio hG hL hX b l)).1
  · exact alg_of_size_iterate_mono hG (show 2 ≤ 3 by norm_num) (alg_of_size_ratio hG hL hX b l)

private theorem alg_of_size_chart_tuple (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    AlgOfSize2 (G^[3] g) X.v (X.eventual_base_mem b ε φ a) := by
  rcases a with j | t
  · exact alg_of_size_ambient_coord hG hX 3 _
  · exact alg_of_size_shifted_ratio hG hL hX b ε _

private theorem alg_of_size_log_jacobian (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g)
    {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hSelection6 : X.IsAdaptedDerivationBasis shiftDerivation) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    AlgOfSize2 (G^[6] g) X.v (ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem b ε φ)) := by
  have hEntryBound : ∀ a i, AlgOfSize2 (G^[5] g) X.v (shiftDerivation a (X.eventual_base_mem b ε φ i) / X.eventual_base_mem b ε φ i) := by
    intro a i
    have hu := alg_of_size_chart_tuple hG hL hX b ε φ i
    have hd := alg_of_size_derivation hG hL hX (shiftDerivation a) (basis_coord_zero_or_one hX hSelection6 a) (show 1 ≤ 3 by norm_num) hu
    have hi := (alg_of_size_add_mul_inv hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (alg_of_size_add_mul_inv hL hX hd hi).2.1
  unfold ArithmeticCore.V.logJacobianDet
  exact alg_of_size_det hG hL hX _ (card_independent_indices_le hX) fun a i => hEntryBound a i

private theorem alg_of_size_form_eval (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (i : Fin p) (t : X.T) :
    AlgOfSize2 (G^[3] g) X.v (X.filtration i t) := by
  have hD : ∀ l, AlgOfSize2 (G^[2] g) X.v (X.D t (X.coord5 l)) := fun l =>
    alg_of_size_derivation hG hL hX (X.D t) (derivation_coord_zero_or_one hX t) le_rfl (alg_of_size_ambient_coord hG hX 1 (.inr l))
  refine alg_of_size_of_quot (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.coord5 l)) ?_ ?_
  · rintro (j | l)
    · exact alg_of_size_ambient_coord hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, bounded_one _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Bounded2 (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (bounded_X _)
    refine (Bounded2.sum2 _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.val_add_le (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.le_growth_iterate 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.val_add_le (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [filtration, aeval_rename, map_sum]

private theorem alg_of_size_minor (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) (s : Option X.T) :
    AlgOfSize2 (G^[4] g) X.v (X.f s) :=
  alg_of_size_det hG hL hX _ (card_derivation_indices_le hX) fun t t' => alg_of_size_form_eval hG hL hX _ _

private theorem alg_of_size_restricted_coord (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : AlgOfSize2 (G^[1] g) X.v (X.pairCoords b) := by
  induction b using Fin.cases with
  | zero => exact alg_of_size_zero_or_one hL hX (Or.inr (by simp [CoordinateHeightReduction.paddedCoordinates]))
  | succ b =>
    show AlgOfSize2 _ _ (CoordinateHeightReduction.paddedCoordinates X.W b.succ)
    rw [CoordinateHeightReduction.paddedCoordinates, Fin.cons_succ]
    unfold CoordinateHeightReduction.nonzeroEntry
    split_ifs
    · exact alg_of_size_zero_or_one hL hX (Or.inr rfl)
    · exact alg_of_size_ambient_coord hG hX 1 _

private theorem quot_of_size_of_alg_of_size (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : AlgOfSize2 (G^[k] g) X.v x) : QuotOfSize2 (G^[k + 1] g) X.pairCoords x := by
  have hlt : g < G^[1] g := hG.lowerTail g
  have hLeEstimate : G^[1] g ≤ G^[k] g := hG.iterate_growth_le_tower hk le_rfl
  have hGraded14 : (independentParameters hX).StructuralData (G^[k] g) X.pairCoords :=
    ⟨(card_independent_indices_le hX).trans (hG.le_growth_iterate k g), by have := card_ambient_indices_le hX; simp only [Fintype.card_fin]; omega,
      fun b => alg_of_size_iterate_mono hG hk (alg_of_size_restricted_coord hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.pairCoords) = ⊤ :=
    (CoordinateHeightReduction.adjoin_padded_coordinates_eq_gen X.W).trans hX.genTop
  have hmem : x ∈ gen X.pairCoords := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.pairCoords)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (independentParameters hX) _ _ X.pairCoords x hGraded14 hx hmem

private theorem coords_index_eq_v (hX : X.satisfiesStageHypotheses g) (a : X.U ⊕ X.T) : X.pairCoords (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [v_eq_W_sum_map] at h0 ⊢
  simp [index, CoordinateHeightReduction.paddedCoordinates, CoordinateHeightReduction.nonzeroEntry, h0]

private theorem alg_of_size_reindex {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : AlgOfSize2 m y x) : AlgOfSize2 m (y ∘ e.symm) x := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hHNonneg ?_, hErrorBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem card_chart_choice_le_iterate_three (hG : Good G) (hX : X.satisfiesStageHypotheses g) : Fintype.card X.ChartChoice ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.twice_pow_le (i := 0) le_rfl le_rfl
  have hPowBound8 : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.two_pow_le_growth (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have hProdBound : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.val_prod_le_add htwo hPowBound8
  have hR5 : r + 1 ≤ G^[2] g := hr.trans (hG.le_growth_iterate 2 g)
  have hc : Fintype.card X.ChartChoice = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [ChartChoice, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.val_prod_le_add hR5 hProdBound

private theorem card_four_images_union_singleton_le {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have finiteness_branch_of_auxiliary_results := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have slotLabels := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have twice_combined_width_bound := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 twice_combined_width_bound
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) (hX : X.satisfiesStageHypotheses g)
  {shiftDerivation : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hSelection6 : X.IsAdaptedDerivationBasis shiftDerivation)
include hG hL hX hSelection6

theorem evaluation_set_few_optimal : Field.IsAdmissible8 (stageSizeBound G g) X.v (X.exceptionalValues shiftDerivation) := by
  have hForty : ∀ {k}, k ≤ 40 → G^[k] g ≤ stageSizeBound G g := fun hk => hG.iterate_growth_le_tower hk le_rfl
  refine And.intro ?_ fun x hx => AlgOfSize2.mono (hForty (show 6 ≤ 40 by norm_num)) ?_
  · have hF := card_chart_choice_le_iterate_three hG hX
    have hV := card_ambient_indices_le hX
    have hT := card_derivation_indices_le hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.lowerTail g; have := hG.iterate_growth_le_tower (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.val_prod_le_add h5 le_rfl
    have hc : (X.exceptionalValues shiftDerivation).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.ChartChoice + Fintype.card (Option X.T) + 1 := card_four_images_union_singleton_le X.W (fun i => (X.W i)⁻¹)
      (fun β : X.ChartChoice => ArithmeticCore.V.logJacobianDet (fun a => shiftDerivation a) (X.eventual_base_mem β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (hForty (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [exceptionalValues, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact alg_of_size_ambient_coord hG hX 6 i
    · exact alg_of_size_iterate_mono hG (show 1 ≤ 6 by norm_num)
        (alg_of_size_add_mul_inv hL hX (alg_of_size_ambient_coord hG hX 0 i) (alg_of_size_ambient_coord hG hX 0 i)).2.2
    · exact alg_of_size_log_jacobian hG hL hX hSelection6 _ _ _
    · exact alg_of_size_iterate_mono hG (show 4 ≤ 6 by norm_num) (alg_of_size_minor hG hL hX s)
    · exact alg_of_size_iterate_mono hG (show 5 ≤ 6 by norm_num)
        (alg_of_size_add_mul_inv hL hX (alg_of_size_minor hG hL hX none) (alg_of_size_minor hG hL hX none)).2.2

theorem pair_chart_tuple_quot_of_size (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.pair2 hX shiftDerivation).n) : QuotOfSize2 (stageSizeBound G g) (X.pair2 hX shiftDerivation).x (X.pairChartTuple hX shiftDerivation b ε φ i) :=
  QuotOfSize2.mono (hG.iterate_growth_le_tower (show 4 ≤ 40 by norm_num) le_rfl)
    (quot_of_size_of_alg_of_size hG hL hX (show 1 ≤ 3 by norm_num) (alg_of_size_chart_tuple hG hL hX b ε φ _))

theorem pair_bounded : PairBounded2 (stageSizeBound G g) (X.pair2 hX shiftDerivation) (X.pairCoordIndex hX shiftDerivation) := by
  have hx : (X.pair2 hX shiftDerivation).x ∘ X.pairCoordIndex hX shiftDerivation = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => coords_index_eq_v hX _
  have hgLower2 : G^[1] g ≤ stageSizeBound G g := hG.iterate_growth_le_tower (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => bounded_one _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ stageSizeBound G g
    have := card_ambient_indices_le hX
    have : g < G^[1] g := hG.lowerTail g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact alg_of_size_reindex _ (AlgOfSize2.mono hgLower2 (alg_of_size_restricted_coord hG hL hX b))

theorem regular_ratio_quot_of_size (i : Fin ((X.pair2 hX shiftDerivation).n + 1)) :
    QuotOfSize2 (stageSizeBound G g) (X.pair2 hX shiftDerivation).x (X.normalizedPairCoords hX shiftDerivation i / X.normalizedPairCoords hX shiftDerivation 0) := by
  have h0 : X.normalizedPairCoords hX shiftDerivation 0 = 1 := by simp [normalizedPairCoords]
  rw [h0, div_one]
  refine QuotOfSize2.mono (hG.iterate_growth_le_tower (show 7 ≤ 40 by norm_num) le_rfl)
    (quot_of_size_of_alg_of_size hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact alg_of_size_iterate_mono hG (show 1 ≤ 6 by norm_num) (alg_of_size_zero_or_one hL hX (Or.inr h0))
  | succ i =>
    simp only [normalizedPairCoords, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact alg_of_size_ambient_coord hG hX 6 _
    · show AlgOfSize2 _ _ (X.f (some s) / X.f none)
      have hi := (alg_of_size_add_mul_inv hL hX (alg_of_size_minor hG hL hX none) (alg_of_size_minor hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (alg_of_size_add_mul_inv hL hX (alg_of_size_iterate_mono hG (show 4 ≤ 5 by norm_num) (alg_of_size_minor hG hL hX (some s))) hi).2.1

theorem card_chart_choice_le_instance_size : Fintype.card X.ChartChoice ≤ stageSizeBound G g :=
  (card_chart_choice_le_iterate_three hG hX).trans (hG.iterate_growth_le_tower (show 3 ≤ 40 by norm_num) le_rfl)

end ArithmeticResults.LogCotangent2.LocalHeightBoundStatement.WeightedCopyFamily
