/- Reading edition
Transfers weight bounds and translation behavior along the renaming of uniform-depth Witt
variables into a model variable set, and proves vanishing of polynomials on small integer
grids yields zero.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import Q.AdditionalResults.L.LowWeightZeroSlotReduction

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def evalCoeffs (v : CoordIndex fun _ : Fin d => n) : WittAuxiliary.V d := v.1

theorem coordEmbed_injective : Function.Injective (evalCoeffs : CoordIndex (fun _ : Fin d => n) → WittAuxiliary.V d) :=
    Subtype.val_injective

theorem indicatorWeight_univ {ι : Type} [Fintype ι] [DecidableEq ι] : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [indicatorWeight2]

theorem weight_mapDomain_eq_indexWeight (a : WittMultiIndex fun _ : Fin d => n) :
    (Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain evalCoeffs) : ℝ) = indexWeight p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain evalCoeffs) =
      Finsupp.weight (scaledCoordWeight p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj coordEmbed_injective]
    simp [scaledCoordWeight, WittAuxiliary.slotVectorWeight, evalCoeffs]
  rw [e, ← mul_div_assoc, ← indicatorWeight_univ, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem exists_support_mapDomain {Q : CoordPolynomial K fun _ : Fin d => n} {b : WittAuxiliary.V d →₀ ℕ} (hb :
    b ∈ (rename evalCoeffs Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain evalCoeffs := by
  classical
  rw [support_rename_of_injective coordEmbed_injective, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem weightAtMost_rename_degeneration {N : ℝ} {Q : CoordPolynomial K fun _ : Fin d => n} (hQ : Q ∈ weightAtMost p _ K 1 N) :
    WittAuxiliary.WeightedDegeneration (WittAuxiliary.slotVectorWeight p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename evalCoeffs Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_mapDomain hb
  refine Nat.le_floor ?_
  rw [weight_mapDomain_eq_indexWeight]
  exact mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hQ a ha) (by positivity)

theorem weightAbove_rename {θ : ℝ} (hθ : 0 < θ) {Q : CoordPolynomial K fun _ : Fin d => n} (hQ : Q ∈ weightAbove p _ K 1 θ) :
    WittAuxiliary.WeightedOrderAtLeast (WittAuxiliary.slotVectorWeight p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename evalCoeffs Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := exists_support_mapDomain hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [weight_mapDomain_eq_indexWeight]
  exact mul_lt_mul_of_pos_right (mem_weight_gt_iff.1 hQ a ha) (by positivity)

theorem rename_supported_low (Q : CoordPolynomial K fun _ : Fin d => n) :
    rename evalCoeffs Q ∈ supported K {v : WittAuxiliary.V d | WittAuxiliary.variableRank v < n * d} := by
  classical
  rw [mem_supported]
  intro v hvMemVars
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename evalCoeffs Q (Finset.mem_coe.1 hvMemVars))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem translate_rename_comm (z : CoordinateFamily p (Fin d) K) (Q : CoordPolynomial K fun _ : Fin d => n) :
    WittAuxiliary.trans z (rename evalCoeffs Q) = rename evalCoeffs (translateWitt _ K z Q) := by
  have e : WittAuxiliary.trans z (rename evalCoeffs Q) =
      ev K (fun _ : Fin d => n) (fun i => WittAuxiliary.constantLift p K (MvPolynomial (WittAuxiliary.V d) K)
          (z i) + WittAuxiliary.wittVariables p K i) Q := by
    rw [WittAuxiliary.trans, WittAuxiliary.ev, aeval_rename]
    rfl
  rw [e, translateWitt, ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
  rw [CoordinateFamily.map_add2, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [CoordinateFamily.map, WittAuxiliary.constantLift]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) evalCoeffs (⟨(i, j), j.2⟩ : CoordIndex fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, CoordinateFamily.map, wittVariables,
        WittAuxiliary.wittVariables, j.2, evalCoeffs]

omit [Fact p.Prime] in
theorem eq_zero_of_eval_box_eq_zero [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem exists_bounded_coeffs_det_ne_zero (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WittAuxiliary.exists_uniform_vanishing_polynomial (n * d) M
  refine ⟨D, fun p _ hpCondition K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hNeZero15
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hFloorNLeMulFloorSucc : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hEigen, hEigenAux⟩ := hD (WittAuxiliary.shift_isEigen (p := p) (n := d) (k := K)) (rename evalCoeffs Q) _ _
    (fun h => hNeZero15 (rename_injective evalCoeffs coordEmbed_injective (by simpa using h))) (rename_supported_low Q)
        (weightAtMost_rename_degeneration hQ)
    (Nat.succ_pos _) hFloorNLeMulFloorSucc
  obtain ⟨H₀, rfl, hEigenPreimage⟩ := WittAuxiliary.ZeroSlotReduction.exists_zero_slot_poly_of_degree_lt hpCondition hEigen
  refine hH ?_
  rw [eq_zero_of_eval_box_eq_zero hpCondition hEigenPreimage fun ω h => ?_, map_zero]
  have h2 := hEigenAux (WittAuxiliary.trans (integerWittPoint p K ω)) (WittAuxiliary.trans_isSplitGadget _)
      (WittAuxiliary.trans_compatible_shift _) (by
    rw [translate_rename_comm]
    exact weightAbove_rename hθ (hω ω h))
  rw [WittAuxiliary.constantCoeff_trans, WittAuxiliary.ev, aeval_rename] at h2
  simpa [Function.comp_def, integerWittPoint_coeff_zero, aeval_eq_eval] using h2

end AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer
