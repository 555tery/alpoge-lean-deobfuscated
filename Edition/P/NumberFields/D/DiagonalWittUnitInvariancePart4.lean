/- Reading edition
Combines equal-weight transvection invariance with replicated weight estimates to bound
the squared distance for diagonal unit matrices by four times the block Gram energy
divided by N.
-/

import P.NumberFields.T.TeichmullerShearsAndPrincipalUnitsPart2
import P.NumberFields.D.DiagonalWittUnitInvariancePart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace PrincipalUnitDiagonalReduction

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_of_isUnit_det {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (ResidueClosureWittVectors p)}
    (hM : IsUnit M.det) : IsFrame2 M := by
  have hDetOne5 : IsUnit ((WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hDetOne5)
  unfold IsFrame2
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem isFrame_diagonal_of_isUnit {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → ResidueClosureWittVectors p} (hd : ∀ r, IsUnit (d r)) :
    IsFrame2 (Matrix.diagonal d) :=
  isFrame_of_isUnit_det (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem isUnit_of_p_dvd_sub_one {v : ResidueClosureWittVectors p} (hWitness : (p : ResidueClosureWittVectors p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hWitness
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem tailWeight_add_le {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : level2 f (m + c) ≤ level2 f m := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_eq_updateRow_one {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : ResidueClosureWittVectors p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (ResidueClosureWittVectors p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → ResidueClosureWittVectors p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLEqY : l = y
      · subst hLEqY; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLEqY, Ne.symm hl, Ne.symm hLEqY]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def reciprocalPairEntries {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (ResidueClosureWittVectors p)ˣ) : ρ → ResidueClosureWittVectors p :=
  fun r => if r = x then (v : ResidueClosureWittVectors p) else if r = y then ((v⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p) else 1

theorem diagonal_pair_eq_six_transvections {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (ResidueClosureWittVectors p)ˣ) :
    Matrix.diagonal (reciprocalPairEntries x y v) = Matrix.transvection x y (v : ResidueClosureWittVectors p) *
      (Matrix.transvection y x (-((v⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p)) * (Matrix.transvection x y (v : ResidueClosureWittVectors p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : ResidueClosureWittVectors p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hWitness : (v : ResidueClosureWittVectors p) * ((v⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, reciprocalPairEntries, Matrix.diagonal_apply]
    by_cases hLEqX : l = x
    · rw [hLEqX]; simp [hxy.symm]
    · by_cases hLEqY : l = y
      · rw [hLEqY]; simp [hxy, hWitness]
      · simp [Ne.symm hLEqX, Ne.symm hLEqY]
  · by_cases hrEq4 : r = y
    · rw [hrEq4]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, reciprocalPairEntries, Matrix.diagonal_apply]
      by_cases hLEqX : l = x
      · rw [hLEqX]; simp [hxy.symm]
      · by_cases hLEqY : l = y
        · rw [hLEqY]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLEqX, Ne.symm hLEqY]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hrEq4,
        reciprocalPairEntries, Matrix.diagonal_apply, Matrix.one_apply, hrx, hrEq4, ite_false]

section CancelsOnSteps

variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def CancelsOnSteps (M : Matrix ρ ρ (ResidueClosureWittVectors p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) → ξ E M b = ζ E b

def FrameLeftInvariance : Prop :=
  ∀ M : Matrix ρ ρ (ResidueClosureWittVectors p), CancelsOnSteps ζ ξ b M → ∀ (Z : ρ → SampleDomain → ZMod (p ^ n)) (w : Matrix ρ ρ (ResidueClosureWittVectors p)),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z (M * w) b = ξ Z w b

def TeichmullerShearBaseLaw : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : PrimeCoordinates.PrimeFieldClosure p), x ≠ y →
    (∀ m, level2 (fun j => b (x, j)) (m + c) ≤ level2 (fun j => b (y, j)) m) →
    ∀ E : ρ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (ResidueClosureWittVectors p)).updateRow x (Pi.single x (1 : ResidueClosureWittVectors p) +
        ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t) • (Pi.single y (1 : ResidueClosureWittVectors p) : ρ → ResidueClosureWittVectors p))) b = ζ E b

variable {ζ ξ b}

theorem cancels_one (h : WittFrameBaseLaws ζ ξ) : CancelsOnSteps ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem CancelsOnSteps.mul (hR : FrameLeftInvariance ζ ξ b) {M M' : Matrix ρ ρ (ResidueClosureWittVectors p)} (hM : CancelsOnSteps ζ ξ b M)
    (hM' : CancelsOnSteps ζ ξ b M') : CancelsOnSteps ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isFrame_of_isUnit_det hM'.1)]; exact hM'.2 E hE⟩

theorem CancelsOnSteps.of_congr_mod_prime_pow (h : WittFrameBaseLaws ζ ξ) {M M' : Matrix ρ ρ (ResidueClosureWittVectors p)} (hM : CancelsOnSteps ζ ξ b M) (hDetOne5 : IsUnit M'.det)
    (hc : ∀ x y, (p : ResidueClosureWittVectors p) ^ n ∣ M x y - M' x y) : CancelsOnSteps ζ ξ b M' :=
  ⟨hDetOne5, fun E hE => (h.congr E M M' b hE (isFrame_of_isUnit_det hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem cancels_teichmuller_transvection (hS : TeichmullerShearBaseLaw ζ ξ b) {x y : ρ} (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : PrimeCoordinates.PrimeFieldClosure p) : CancelsOnSteps ζ ξ b (Matrix.transvection x y ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [transvection_eq_updateRow_one hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact tailWeight_add_le _ m c) E hE

theorem cancels_on_steps_transvection (h : WittFrameBaseLaws ζ ξ) (hR : FrameLeftInvariance ζ ξ b) (hS : TeichmullerShearBaseLaw ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : ResidueClosureWittVectors p) : CancelsOnSteps ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : ResidueClosureWittVectors p, CancelsOnSteps ζ ξ b (Matrix.transvection x y ((p : ResidueClosureWittVectors p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (cancels_one h).of_congr_mod_prime_pow h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one) fun r l => ?_
    have hdvd : (p : ResidueClosureWittVectors p) ^ n ∣ (p : ResidueClosureWittVectors p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := UnitRowInvarianceOfDiagonalLaws.prime_dvd_of_coeff_zero_eq_zero (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : ResidueClosureWittVectors p) ^ j * s =
        (p : ResidueClosureWittVectors p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : ResidueClosureWittVectors p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (cancels_teichmuller_transvection hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem cancels_reciprocal_diagonal (h : WittFrameBaseLaws ζ ξ) (hR : FrameLeftInvariance ζ ξ b) (hS : TeichmullerShearBaseLaw ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (ResidueClosureWittVectors p)ˣ) : CancelsOnSteps ζ ξ b (Matrix.diagonal (reciprocalPairEntries x y v)) := by
  have T := cancels_on_steps_transvection h hR hS hxy hb
  have T' := cancels_on_steps_transvection h hR hS hxy.symm fun j => (hb j).symm
  rw [diagonal_pair_eq_six_transvections hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem cancels_diagonal_prod (h : WittFrameBaseLaws ζ ξ) (hR : FrameLeftInvariance ζ ξ b) {ι : Type} (s : Finset ι) (f : ι → ρ → ResidueClosureWittVectors p)
    (hf : ∀ k ∈ s, CancelsOnSteps ζ ξ b (Matrix.diagonal (f k))) :
    CancelsOnSteps ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cancels_one h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end CancelsOnSteps

section Points

variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n}

def blockGramEnergy {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ (β, j) (β, j') * a (β, j')

def extendWeightsByZero2 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def scaledCopyWeights {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def extendWeightsAt {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem combination_zero_weights (hSmulCompat : FrameWeightHomogeneity ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix ρ A (ResidueClosureWittVectors p)) (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hSmulCompat Z w 0 0 hDataZ hw
    _ = 0 := zero_smul' _

theorem combination_eq_of_rows_eq_on_support (hsub : FrameRowRestriction ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [Fintype τ]
    (Z : A → SampleDomain → ZMod (p ^ n)) {w w' : Matrix ρ A (ResidueClosureWittVectors p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hDataZ : Uniform2 (fun ω α => Z α ω)) (hw : IsFrame2 w) (hw' : IsFrame2 w') (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hRowEq2 : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hSubEq : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (hRowEq2 t) l
  exact (hsub Z w e b hDataZ hw hb).trans ((congrArg (fun M => ξ Z M _) hSubEq).trans (hsub Z w' e b hDataZ hw' hb).symm)

theorem diagonal_combination_extend_zero (h : WittFrameBaseLaws ζ ξ) (hsub : FrameRowRestriction ξ) {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B]
    [DecidableEq B] (E : σ → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 (fun ω α => E α ω))
    (hNondegenerate15 : Uniform2 (fun ω α => Sum.elim E V α ω)) {d : σ → ResidueClosureWittVectors p} {g : B → ResidueClosureWittVectors p} (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (extendWeightsByZero2 a) = ξ E (Matrix.diagonal d) a := by
  have hUnit : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hNondegenerate15 (isFrame_diagonal_of_isUnit hUnit) (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : Uniform2 (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hPull := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hNondegenerate15 hLU (isFrame_diagonal_of_isUnit hd)
  simp only [hLE] at hPull
  refine (Eq.trans ?_ hPull.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem block_min_gram_sum_eq_sum_blocks {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [EffectiveMixedShimuraModelForm.blockMinGram, Ne.symm hr']]

theorem gram_sum_scaled_copy_weights {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (scaledCopyWeights (B := Fin N) a t x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram (σ ⊕ σ × Fin N) n κ x y *
      scaledCopyWeights (B := Fin N) a t y = (t : ℝ) ^ 2 * N * blockGramEnergy κ a := by
  rw [block_min_gram_sum_eq_sum_blocks, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [scaledCopyWeights, blockGramEnergy, EffectiveMixedShimuraModelForm.blockMinGram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem diagonal_row_eq_of_entry_eq {ρ : Type} [DecidableEq ρ] {f f' : ρ → ResidueClosureWittVectors p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem add_sq_le_twice_sum_sq (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem reduction_dist_sq_le_step_error_sum {κ : ℝ} (h : WittFrameBaseLaws ζ ξ) (hAddRelation : FrameWeightAdditivity ξ) (hSmulCompat : FrameWeightHomogeneity ξ) (hsub : FrameRowRestriction ξ)
    (hNormBound32 : FrameGramFormula ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), FrameLeftInvariance ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), TeichmullerShearBaseLaw ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) {u : σ → ResidueClosureWittVectors p}
    (hE : Uniform2 (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * blockGramEnergy κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.remove_basic_tensor (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → ResidueClosureWittVectors p := fun r => (((hu r.1).unit⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p) with hgDef2
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IsFrame2 (Matrix.diagonal (Sum.elim u g)) :=
    isFrame_diagonal_of_isUnit fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IsFrame2 (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (ResidueClosureWittVectors p)) := isFrame_of_isUnit_det (by simp)
  have hXiTerm : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extendWeightsAt a i) =
      ξ (Sum.elim E V) 1 (extendWeightsAt a i) := by
    intro i
    have hk := cancels_diagonal_prod (b := extendWeightsAt a i) h (hR _) Finset.univ
      (fun β => reciprocalPairEntries (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => cancels_reciprocal_diagonal h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [extendWeightsAt]) _)
    refine (combination_eq_of_rows_eq_on_support hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (isFrame_of_isUnit_det hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [extendWeightsAt, hi]
    · rintro (β | β) <;> refine diagonal_row_eq_of_entry_eq ?_ <;>
        simp [reciprocalPairEntries, Finset.prod_ite_eq, hgDef2, Function.Embedding.sumMap]
  have hXiSum : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (∑ i ∈ s, extendWeightsAt a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, extendWeightsAt a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (combination_zero_weights hSmulCompat _ _ hV hUf).trans (combination_zero_weights hSmulCompat _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hAddRelation _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (hXiTerm i) ih).trans (hAddRelation _ _ _ _ hV h1f).symm)
  have hAvgEq : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, extendWeightsAt a i = extendWeightsByZero2 a + scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [extendWeightsAt, extendWeightsByZero2, scaledCopyWeights, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [extendWeightsAt, extendWeightsByZero2, scaledCopyWeights, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extendWeightsByZero2 a + scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (extendWeightsByZero2 a + scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← hAvgEq]
    exact (hSmulCompat _ _ _ _ hV hUf).trans ((congrArg _ (hXiSum Finset.univ)).trans (hSmulCompat _ _ _ _ hV h1f).symm)
  have hXiAvg : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extendWeightsByZero2 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (extendWeightsByZero2 a) ⊞₂ ξ (Sum.elim E V) 1 (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (hAddRelation _ _ _ _ hV hUf).symm.trans (heq.trans (hAddRelation _ _ _ _ hV h1f))
  have hX := diagonal_combination_extend_zero h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (ResidueClosureWittVectors p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : ResidueClosureWittVectors p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (extendWeightsByZero2 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (extendWeightsByZero2 a)) h1).trans
      ((diagonal_combination_extend_zero h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (ResidueClosureWittVectors p), IsFrame2 w →
      norm2 (ξ (Sum.elim E V) w (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 = 1 / N * blockGramEnergy κ a := by
    intro w hw
    rw [← MetricCone2.inner_self]
    refine (hNormBound32 _ _ _ _ hV hw).trans ((gram_sum_scaled_copy_weights κ a N _).trans ?_)
    have hNNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      norm2 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        norm2 (ξ (Sum.elim E V) 1 (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extendWeightsByZero2 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [dist_self_box, hXiAvg, dist_comm, dist_self_box]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (norm2 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          norm2 (ξ (Sum.elim E V) 1 (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (norm2 (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          norm2 (ξ (Sum.elim E V) 1 (scaledCopyWeights (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) := add_sq_le_twice_sum_sq _ _
    _ = 4 * blockGramEnergy κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end PrincipalUnitDiagonalReduction

open PrincipalUnitDiagonalReduction in
theorem principal_unit_diagonal_of_estimates : PrincipalUnitDiagonalReduction := by
  intro hNLe hAEstimate hSub hInitial hStep hTU hTS p _ _ W n ζ ξ κ hn hp2 hex hTorsion hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hScale⟩ := hAEstimate hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT
  have key := fun (N : ℕ) (hN : 0 < N) => reduction_dist_sq_le_step_error_sum hTorsion hAdd hScale (hSub hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT)
    (hInitial hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT)
    (fun b M hM Z w hDataZ hw => hStep hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT M b hM.1 hM.2 Z w hDataZ hw)
    (fun b x y c t hxy hl E' hEMem => hTS hNLe hStep hTU p W n ζ ξ κ hn hp2 hex hTorsion hT E' b x y c t hxy hEMem hl)
    E a hE (fun β => isUnit_of_p_dvd_sub_one (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * blockGramEnergy κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hDistSqPos : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hDistSqPos] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
