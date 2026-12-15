/- Reading edition
Bounds the product of a determinant norm and local volume using uniform bounds on
transformed rows, then combines the place estimates.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
import P.Vojta.V.VolumeStabilizationFromBoundedRows
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.stages2 Matrix
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize2 e y x) : AlgOfSize2 e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem ht_nonneg9 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem admissible_antitone_right {X : GaussianRayAgreement} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.Admissible4 g e J) :
    X.Admissible4 g e' J := by
  obtain ⟨hsize, hLowerBound16, ⟨hIndexJ, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, hLowerBound16, ⟨h'.trans hIndexJ, fun k =>
    (mul_le_mul_of_nonneg_right h' (ht_nonneg9 _)).trans (hc k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 h hf)⟩

private theorem bound_nonneg2 (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem det_norm_mul_local_volume_le (slot_optional_label_card_le : ProductFormulaProperties) (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (hRowBound5 : ∀ f ∈ Φ, X.admissibleTermAssignment E w f → ∀ a, placeNorm w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    placeNorm w e.det * X.localVolume E Φ v w ≤ archimedeanFactor2 (stageFactor w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, placeNorm w x = stageFactor w x := fun x => (slot_optional_label_card_le.1 w x).symm
  have hR : 0 ≤ archimedeanFactor2 (stageFactor w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (ArithmeticCore.V.AbcCriteria.Main9.VolumeStabilizationOfBoundedRowTransforms.component_entropy_factorial_nonneg _ r) (pow_nonneg (bound_nonneg2 Λ w) r)
  rw [mul_one, hw, GaussianRayAgreement.localVolume, determinantValue, Real.mul_iSup_of_nonneg ((stageFactor w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases imported_bound_spec : ∀ b, X.admissibleTermAssignment E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine ArithmeticCore.V.AbcCriteria.Main9.VolumeStabilizationOfBoundedRowTransforms.det_le_component_entropy_factorial_mul_pow (stageFactor w) _ fun b c => ?_
    rw [← hw]
    have hAction4 := hRowBound5 _ (f b).2 (imported_bound_spec b) c
    convert hAction4 using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      imported_bound_spec b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 imported_bound_spec
    have hz : (Matrix.of fun b a => (if X.admissibleTermAssignment E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem volume_estimate_of_row_bounds : VolumeUpperBoundStep := by
  intro slot_optional_label_card_le sum G G' hlift limitData X E Φ r g v Λ J hStageBound hLevelAux hVanish hRowBound5
  obtain ⟨e, he, hFormula⟩ := hRowBound5
  have hgGrowth : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := limitData X E Φ g (Fin r) v J (admissible_antitone_right hgGrowth hStageBound) hLevelAux hVanish
  have key := sum (X.localVolume E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, det_norm_mul_local_volume_le slot_optional_label_card_le X E Φ v e Λ w (hFormula w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.factorial_le_growth (i := 0) le_rfl) (by norm_num)
  have hFactorialAux2 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end ArithmeticCore.V.Main7.Main9
