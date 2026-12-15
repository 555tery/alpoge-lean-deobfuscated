/- Reading edition
Combines weight inclusions, invariance under residue reduction and geometric evaluation
identities with the supplied estimates to establish the auxiliary Witt bound.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.Arithmetic.S.ScaledWittDimensionComparison

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 Orthogonal2 GaussianFiltrationData coordLevel coordinatesOverSlots ratIndicator atomCount atomCount_map)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordIndex CoordPolynomial truncatedSpace integerWittPoint weightAtMost weightBelow translatedWeightAbove indicatorWeight2 ev mem_weightAtMost_iff mem_weight_lt_iff mem_weight_gt_iff)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem weight_at_most_le_below_of_lt {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    weightAtMost p dep (PrimeFieldClosure2 p) ω γ ≤ weightBelow p dep (PrimeFieldClosure2 p) ω γ' :=
  fun _ hQ => mem_weight_lt_iff.2 fun a ha => lt_of_le_of_lt (mem_weightAtMost_iff.1 hQ a ha) h

private theorem weight_below_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightBelow p dep (PrimeFieldClosure2 p) ω γ ≤ weightBelow p dep (PrimeFieldClosure2 p) ω γ' :=
  fun _ hQ => mem_weight_lt_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_lt_iff.1 hQ a ha) h

private theorem translated_weight_above_antitone {y : CoordinateModels.WittPolynomials.CoordinateFamily p ι (PrimeFieldClosure2 p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    translatedWeightAbove dep (PrimeFieldClosure2 p) y ω θ ≤ translatedWeightAbove dep (PrimeFieldClosure2 p) y ω θ' :=
  fun _ hQ => mem_weight_gt_iff.2 fun a ha => lt_of_le_of_lt h (mem_weight_gt_iff.1 hQ a ha)

private theorem ev_integer_residue_eq {n : ℕ} (hCoordinateDependence : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) z) :=
  CoordinateModels.WittPolynomials.ev_eq_of_truncate_eq fun l =>
    CoordinateModels.WittPolynomials.truncate_integer_family_of_mod_eq (G.ScaleEvaluation.zmod_val_cast_modEq (hCoordinateDependence l) _)

private theorem lattice_expression_le_uniform_bound [DecidableEq ι] (N N' : ℝ) :
    ∀ x : LatticeExpression (Constraint ι (ι → ℤ)), exprSubmodule p dep N N' x ≤ weightBelow p dep (PrimeFieldClosure2 p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (lattice_expression_le_uniform_bound N N' x)
  | .inf x y => sup_le (lattice_expression_le_uniform_bound N N' x) (lattice_expression_le_uniform_bound N N' y)
end Spaces

section CMFieldProperties2
variable {ι : Type}

private theorem map_shift_join_atoms {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((joinedThresholdExpr w ws T c).map (contractAtom e)).map (G.mapConstraint g) =
      joinedThresholdExpr (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [joinedThresholdExpr, LatticeExpression.joinExpressions, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (LatticeExpression.sup _) ih

private theorem prelim_valid_of_shift_map {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : LatticeExpression (Constraint ι V)}
    (hK : K.everyAtom (Constraint.withinBounds k)) : ((K.map (contractAtom e)).map (G.mapConstraint g)).everyAtom Admissible3 := by
  have h : (K.map (contractAtom e)).everyAtom fun a => Admissible3 (G.mapConstraint g a) :=
    LatticeExpression.everyAtom.compose_sum (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact LatticeExpression.everyAtom.compose_sum (fun _ ha => ha) h
end CMFieldProperties2

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
  {X : G.IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)}

private theorem eval_expr_eq_initial_node_eval (d : GaussianFiltrationData ζ κ (coordLevel dep) X) (Y : TailControlledPoint p W.M (coordLevel dep) κ)
    (hY : Y.toGeometricPoint2 = d.interp) {s : InfiniteDepthScaling} {P : Orthogonal2} {σ : ℝ} (hNonzero : Nonempty (G.SignedDigitExpansion dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : LatticeExpression (Constraint ι V)) :
    G.evalConstraintExpr s ζ X σ y x =
      (x.map (G.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (initialNodeLabel Y.toGeometricPoint2 P) := by
  unfold G.evalConstraintExpr
  rw [LatticeExpression.eval_compose, LatticeExpression.eval_map2, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.scale_eval_compat_holds.eval_shift_constraint d hNonzero hA hN hΔ _ T θ
  | c ω γ => exact G.scale_eval_compat_holds.eval_weight_constraint d hNonzero hA hN hΔ ω γ
end Prime

theorem combineLocalBounds : finalGlueReduction := by
  intro scale interp blockOfSubmodules cells upper lower unit transferCongruentPoints bound ι _ _ dep n c E hNonzero hCoordinateDependence hc hE
  obtain ⟨hALower, hExp, hMass, hF4⟩ := bound ι dep n c E (logRadius (c * n))
    (Fintype.card (CoordIndex dep)) (auxiliaryHeight c n E) hNonzero hCoordinateDependence hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (CoordIndex dep) : ℝ) with hb
  set a : ℝ := (logRadius (c * n) : ℝ) with ha
  set F : ℝ := (auxiliaryHeight c n E : ℝ) with hF
  have hNonempty3 : Nonempty (G.SignedDigitExpansion dep) := ⟨⟨(hNonzero.some, 0), (hCoordinateDependence hNonzero.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (CoordIndex dep) := Fintype.card_pos_iff.2 hNonempty3
  have hOneLeB : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hCoordinateDependence hNonzero.some).1.trans_le (hCoordinateDependence hNonzero.some).2
  have hFourLeE : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have hELeQuarter : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hFourLeE
  have hEEqInv : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : InfiniteDepthScaling := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have hBLeCube : b ≤ b ^ 3 := le_self_pow₀ hOneLeB (by norm_num)
  have hThreeLe2 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, hALower]
  have hELeSquare : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hCubeNonneg : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have hFiveMulBLeF : 5 * b ≤ F := by
    have hSixteenLeESq : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hFourLeE]
    have h1 := mul_le_mul hThreeLe2 hSixteenLeESq (by norm_num) hna.le
    have hx := mul_le_mul hBLeCube h1 (by norm_num) (by positivity)
    linarith only [hx, hF4, hOneLeB]
  have hOneLeF : 1 ≤ F := by linarith
  have hProdLe3 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hNaMulProductLe :=
      mul_le_mul_of_nonneg_left (mul_le_mul hBLeCube hELeSquare (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [hNaMulProductLe, h0, hF4]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [hProdLe3, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hThreeLe2 hOneLeB zero_le_one hna.le, hELeQuarter]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex hScaleAux hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKFFLeSigma : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have hFLeKFF : F ≤ k * F * F := by
    have := mul_le_mul hOneLeK (le_mul_of_one_le_left (by linarith) hOneLeF : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have hSigmaGe5 : 5 ≤ σ := by linarith only [hFLeKFF, hKFFLeSigma, hFiveMulBLeF, hOneLeB]
  have hSigmaPos : 0 < σ := by linarith
  have hCubeRatioLeSigma : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have hESqEqInvSq : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [hESqEqInvSq, div_div_eq_mul_div, div_one]
    linarith only [hF4, hFLeKFF, hKFFLeSigma]
  have sizes : TranscendenceBasisAlgSize (Fintype.card (CoordIndex dep)) n a e σ :=
    ⟨hb1, (hCoordinateDependence hNonzero.some).1.trans_le (hCoordinateDependence hNonzero.some).2, ⟨he0, hELeQuarter⟩, ⟨hALower, hExp⟩, hCubeRatioLeSigma⟩
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hScaleSpec⟩ := scale _ n a e σ P sizes rfl
  have hPGe125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hSigmaGe5 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hPGe125
  have hDepLe : ∀ l, dep l ≤ n := fun l => (hCoordinateDependence l).2
  have lt : ∀ β : CoordIndex dep, coordLevel dep β < n := fun β => lt_of_lt_of_le β.2 (hCoordinateDependence β.1.1).2
  obtain ⟨blocks2⟩ := ex.blocks (coordLevel dep) X lt hScaleAux
  let d : GaussianFiltrationData ζ (σ ^ 2) (coordLevel dep) X := ⟨ex, lt, hScaleAux, blocks2⟩
  obtain ⟨Y, hY⟩ := interp p W n ζ (σ ^ 2) (CoordIndex dep) (coordLevel dep) X d
  obtain ⟨translationData, hTranslationSpec⟩ := d.exists_eventual_translation_data hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (hTranslationSpec.and (blockOfSubmodules p (CoordIndex dep) (coordLevel dep) W.M (σ ^ 2) Y.toGeometricPoint2 P translationData (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, hPiSpec, hdist, hcell⟩ := cells p ι dep
  have hRDeltaNonneg : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hOneLeB]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toGeometricPoint2 P D (1 / (4 * σ)) hRDeltaNonneg (hScaleSpec.trans_le hp) M
  let S : ScaledSetup p dep n a e σ := ⟨hCoordinateDependence, sizes, hp, W.M, Y, hPiSpec, ⟨π, hdist⟩, Z⟩
  have hPA : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have hPDelta : P.Δ = s.ε * P.N := rfl
  have hNPos2 : 0 < P.N := by rw [hPN]; exact mul_pos s.N_pos hSigmaPos
  have hYEstimate := eval_expr_eq_initial_node_eval d Y hY hNonempty3 hPA hPN hPDelta y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (ValuedLattice.rel_nonneg _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ValuedLattice.rel_triangle _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ValuedLattice.rel_inf_right_le2 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [hYEstimate, hYEstimate, map_shift_join_atoms]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ hQAux => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * ValuedLattice.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ hSigmaPos (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFiveMulBLeF hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, hKFFLeSigma]
    · have hQ' : Q ∈ weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine weight_below_mono ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hNPos2.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine translated_weight_above_antitone (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hNPos2.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.scale_eval_compat_holds.translatedWeight_val_reduce hDepLe]
          refine hQAux _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← ev_integer_residue_eq hDepLe] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [hYEstimate, hYEstimate]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (contractAtom e)).map (G.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (prelim_valid_of_shift_map e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (contractAtom e)).map (G.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (atomCount K' : ℝ) ≤ k := by
        rw [hK', atomCount_map, atomCount_map]
        exact_mod_cast hwK
      have hScaledFLeOne : F * ((atomCount K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one hSigmaPos]
        have h1 : ((atomCount K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) hFiveMulBLeF (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * gaussianMassConstant dep n a e - F * ((atomCount K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (gaussianMassConstant dep n a e - (atomCount K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * ValuedLattice.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [ev_integer_residue_eq hDepLe]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (weight_at_most_le_below_of_lt (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hNPos2) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := transferCongruentPoints p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.ScaleEvaluation.zmod_val_cast_modEq (hCoordinateDependence l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (lattice_expression_le_uniform_bound _ _ _ hFH)⟩

end ArithmeticCore.PrimeBounds
