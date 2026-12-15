/- Reading edition
Proves that scalar and coordinate residues agree across edges and uses connectivity to
select a common representative for compatible local equivalence classes.
-/

import P.Arithmetic.V.ValuationEdgeResidueConditions
import P.Arithmetic.D.DirectionalValuationGrowthAssembly

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem growth_parameters_map : Statement2.VertexCompatibilityDescent := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
theorem direction_le_one_of_norm_le_one (S : DirectionalValuationSystem 2 K F D) (hN :
    isNormCompatible K S.projectedUnitValuation) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [dirValuation_eq_base_of_order_zero S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem norm_lt_one_of_direction_lt_one (S : DirectionalValuationSystem 2 K F D) (hN :
    isNormCompatible K S.projectedUnitValuation) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [dirValuation_eq_base_of_order_zero S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem le_iff_le_of_edge (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem residue_difference_lt_one_across_edge (hl : PreservesResiduesAcrossEdges C) (he : C.Edge e e') {g :
    F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem scalar_residues_agree_across_edges : Statement2.ScalarResiduesAgreeAcrossEdges := by
  intro K F _ _ _ D B T C b hK6 c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((le_iff_le_of_edge C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((le_iff_le_of_edge C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := pick 0 1
  obtain ⟨j, hInvJNonneg, hFirstCond, hSum8⟩ := pick 2 3
  refine norm_lt_one_of_direction_lt_one _ (hN _) e'.2 ?_
  rw [map_sub]
  exact residue_difference_lt_one_across_edge C hl he (fun δ => hg δ i j) (direction_le_one_of_norm_le_one _
      (hN _) _ hc) (s i j i0 hInvJNonneg one_le_I_two hFirstCond)
      (s' i j i0 hInvJNonneg alpha_add_three_le_two_pow_I_two hSum8)

theorem coord_residues_agree_across_edges : Statement2.CoordinateResiduesAgreeAcrossEdges := by
  intro K F _ _ _ D B T C a hK6 exceptionRateNNReal uVec e e' ne hl hN hg hq hTLeL _ hEstimate13 hRoutingBound
      t0 htAux7 hNormHeight2 he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (exceptionRateNNReal i - uVec i) := ⟨_, fun _ => rfl⟩
  have hLeU : u 3 = 0 := by rw [hu, hEstimate13, hRoutingBound, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, htAux7, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = n746359 ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = n746359 ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := exists_coord_valuation_eq_max ((C.S e.1).w e.2) a
    exact le_antisymm (coord_valuation_le_max _ _ _)
      (hk.ge.trans ((le_iff_le_of_edge C he (ne i) fun δ => hq δ k i).2 ((coord_valuation_le_max _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = n746359 ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ n746359 ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := hNormHeight2 (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := residue_difference_lt_one_across_edge C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (direction_le_one_of_norm_le_one _ (hN _) _ (hTLeL j))
          (direction_le_one_of_norm_le_one _ (hN _) _ (hTLeL i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨b1, b2⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [hLeU, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [hLeU, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [hLeU, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [hLeU, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine norm_lt_one_of_direction_lt_one _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ b1 b2)
  · exact b1
  · exact b2
  · exact (congrArg _ hLeU).trans_lt (by simp)

end ArithmeticCore.GaussNorm
