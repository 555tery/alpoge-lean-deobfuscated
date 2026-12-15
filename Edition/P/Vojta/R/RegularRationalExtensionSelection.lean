/- Reading edition
Iterates coordinate elimination from the full set of free coordinates, using recursive
level and multiplicity bounds to obtain a regular extension avoiding bounded relations.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

namespace ExtensionSelectionFromForwardStep

theorem size_mono4 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem avoids_bounded_relations_mono {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : AvoidsBoundedRelations N' m J y) : AvoidsBoundedRelations N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ ArithmeticCore.integerLogHeight (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem mul_log_le_of_exp_ceiling_bound {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (hIndexJ : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPLogNonneg : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (hLogTwoPos.le.trans hX2)
  have hJNonneg : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | hYNonneg
  · simpa using hJNonneg
  have hYPos : (0 : ℝ) < Y := by exact_mod_cast hYNonneg
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log hYPos (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have htNonneg : 0 ≤ t := div_nonneg hJNonneg (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp htNonneg
      linarith
    have hLogYLe : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log hYPos hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have hPtEq : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hLogYLe hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem system_univ {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [coeffNatAbsSum5]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hvMem _ => funext fun l => hvMem l (Finset.mem_univ l)⟩⟩

theorem exists_power_series_correction (hForward5 : ForwardStep) (rescaledSupportFiber : ExtensionLevelGrowth) (hRatioBound16 : RatioConstraintStatement) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : endpointCutWeight a 3 ≤ A) (haLeL3 : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (hIndexJ : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : AvoidsBoundedRelations (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (ratio_const_of_sq_eq a A L m (card τ) i + 2) ^
      size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) : ℕ) : ℝ))⌉₊)
    (hSystem8 : System Y (importedProjectiveLevelBound a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + endpointCutWeight a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + endpointCutWeight a 1)) : ℕ) * Real.log X' ≤ J ∧
      AvoidsBoundedRelations (size (A * (L' + endpointCutWeight a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (ratio_const_of_sq_eq a A L m (card τ) (i + 1) + 2) ^
        size (A * (importedProjectiveLevelBound a A L (i + 1) + endpointCutWeight a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (importedProjectiveLevelBound a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have hCutWeightPos : 0 < endpointCutWeight a 3 := by unfold endpointCutWeight; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, hrUpper, hrLower, hrec⟩ := hRatioBound16 a A L m (card τ) X J hA hL hX (by omega) hIndexJ i hi
  obtain ⟨hiBound, -, hli⟩ := rescaledSupportFiber a A L i hA hL
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) hLogXNonneg) hIndexJ
  have hPowMulLe : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans hPowMulLe)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have hLeMulA : importedProjectiveLevelBound a A L i + endpointCutWeight a 1 ≤ A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : AvoidsBoundedRelations (size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1))) (ratio_const_of_sq_eq a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, importedProjectiveLevelBound a A L i, ratio_const_of_sq_eq a A L m (card τ) i, hXY, hiBound, hli.trans hPowMulLe, hSystem8, ?_, hno⟩
    have hP : 0 < (ratio_const_of_sq_eq a A L m (card τ) i + 2) ^ size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) := by positivity
    exact ExtensionSelectionFromForwardStep.mul_log_le_of_exp_ceiling_bound hP hX hrLower hY
  rcases hForward5 s τ a Y (importedProjectiveLevelBound a A L i) (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) (ratio_const_of_sq_eq a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) hSystem8 hno with hd | ⟨j, hj, hSystemEq⟩
  · exact absurd (ExtensionSelectionFromForwardStep.avoids_bounded_relations_mono (ExtensionSelectionFromForwardStep.size_mono4 hℓ) hrUpper hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (ratio_const_of_sq_eq a A L m (card τ) i + 2) ^ size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) with hPEq
  set Q := (ratio_const_of_sq_eq a A L m (card τ) (i + 1) + 2) ^ size (A * (importedProjectiveLevelBound a A L (i + 1) + endpointCutWeight a 1)) with hQDef
  have hQP : 2 * Q ≤ 2 * P := by
    have : ratio_const_of_sq_eq a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left hJNonneg (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (ratio_const_of_sq_eq a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, hSystemEq⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end ExtensionSelectionFromForwardStep

theorem extension_selection_of_forward_step : ExtensionSelectionFromForwardStep := by
  intro hForward5 rescaledSupportFiber hRatioBound16 s τ _ _ a X L A m J p ω hs hA haLeL3 hL hX hIndexJ hp
  by_contra hNonzero
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (ratio_const_of_sq_eq a A L m (card τ) i + 2) ^
        size (A * (importedProjectiveLevelBound a A L i + endpointCutWeight a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (importedProjectiveLevelBound a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, ExtensionSelectionFromForwardStep.system_univ X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, hSystem8⟩ := ih
      exact (ExtensionSelectionFromForwardStep.exists_power_series_correction hForward5 rescaledSupportFiber hRatioBound16 hs hA haLeL3 hL hX hIndexJ hp hU hXY hY hSystem8).resolve_left hNonzero
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end ArithmeticCore.V.AtlasAssembly.SubstMap
