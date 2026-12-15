/- Reading edition
Absorbs intermediate height terms into larger growth bounds and combines presentation and
cutting hypotheses to derive abelian height estimates.
-/

import P.AdditionalResults.A.AdditionLawsAndPresentationBounds
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets
import P.Vojta.G.GrowthIterationAndJumpClosure

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticCore.V.Vojta

namespace PresentationBounds

theorem absorb_presentation_height_terms {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {g r d : ℕ} (hr : r ≤ g) {h boxCol BoxRow Sc L : ℝ}
    (hSigmaAux14 : 0 ≤ boxCol) (hSl : 0 ≤ BoxRow) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (boxCol + BoxRow + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + boxCol + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (boxCol + BoxRow) + (G' (g + d) : ℝ) * L := by
  have hG := hIndexJ.1
  have hlift := hIndexJ.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.iterate_growth_le_tower (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.add_two_le_growth g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.val_prod_le_add h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.val_add_le (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.growth_le_step hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have hR5 : (r + 1) * (r + 1) ≤ G^[2] b := hG.val_prod_le_add hr1 hr1
    have hCube : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.val_prod_le_add (hG.up hr1 (by norm_num)) hR5
    have hM' : M ≤ G^[4] b := by
      have := hG.val_prod_le_add hCube (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.val_prod_le_add hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have hProductBound5 : A ≤ G^[5] g := hG.up (hG.growth_le_step (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.val_add_le hProductBound5 h5) (by norm_num)
  have hcBound3 : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨hFiveBound, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.le_growth_iterate 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have hCubeLe2 : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.le_growth_iterate 3 _)
      exact hG.up (hG.growth_le_step (hG.val_add_le hg3 hCubeLe2)) (by norm_num)
    exact hlift.le (hG.val_add_le (hG.val_prod_le_add hFiveBound hd) hB) (by norm_num)
  have hCLe2 : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have hcBound2 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast hcBound3
  have hMCast : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have hScLe : Sc ≤ (M : ℝ) * (boxCol + BoxRow + d) := by
    rw [hMCast]; nlinarith [hSc]
  have hNonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + boxCol + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (boxCol + M * (boxCol + BoxRow + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (boxCol + BoxRow) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg hNonneg hSl, mul_nonneg (mul_nonneg hNonneg hMNonneg) hSl]
    _ ≤ (G' g : ℝ) * (boxCol + BoxRow) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem coeffHeight_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight2 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end PresentationBounds

open AbelianHeightBoundTransfer PresentationBounds in
theorem height_bound_of_presentation : PresentationBounds := by
  intro projModel presentation G G' hIndexJ hEstimates hModular g F _ A r c X m n σ law hσ hX hDistEq hsize hSigmaEq hAlgebraic14 P z hz hP
  obtain ⟨n₀, ρ, ω, GroundRelation, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model projModel presentation c
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : ProductCompatibility := ProductCompatibility.mk F r (Fin n₀) ρ hρ ω GroundRelation span closed Algebraic2
  have hEstimate : ∀ Q y, c.RepresentsPoint Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).ne_zero_of_ne_zero
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := importedLogForms.RationalPoint2.Has2.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have hFixed36 := isOn_iff_of_chart_coordinates hf hEstimate
  obtain ⟨cc, hexpr, hcc⟩ := hEstimates S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := hDistEq P' Q' x y ((hFixed36 P').1 hP₁) ((hFixed36 Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize hSigmaEq hAlgebraic14
  rcases hModular S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (hSigmaEq i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((hFixed36 P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← hFixed36, ofMul_mul, map_add]
      exact hb _ ((mem_pulled_back_subgroup_iff f H b).1 hb')
  · have h0 : S.ω.boundaryCount2 z = 0 := boundaryCount_eq_zero_of_empty_boundary hΛ z
    rw [h0] at hz'
    refine .inr (absorb_presentation_height_terms hIndexJ (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => coeffHeight_nonneg (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeffHeight_nonneg (law j l))
      (one_le_one_add_log_abs_discr F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, coeffHeight2 (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, coeffHeight2 (σ i) + ∑ j, ∑ l, coeffHeight2 (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem height_estimate_of_cut_and_presentation : AdditionLawsFromProjectiveModel := by
  intro projModel cut presentation F _ A r c X hX
  obtain ⟨n', σ, hSigmaHalf, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := AbelianHeightBoundTransfer.exists_projective_group_model projModel presentation c
  have hsplit : ∀ y : Fin (r + 1) → Algebraic2, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using hSigmaHalf i
  · rw [hsplit]
    constructor
    · rintro ⟨hyAux12, hSigmaY3⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.RationalPoint2 Algebraic2, Q.Has2 y :=
        importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hyAux12 ⟨o, hΛ o, ho⟩
      have hc : c.RepresentsPoint (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 hSigmaY3⟩
    · rintro ⟨Q, hQ, hQLe6⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.satisfies_equations hρ i, (hσ Q y hQ).1 hQLe6⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete Algebraic2 _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound Algebraic2 _ _ x y hx' hy' j l hjl

end AbelianSetting2
