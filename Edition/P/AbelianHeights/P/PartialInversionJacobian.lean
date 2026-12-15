/- Reading edition
Computes the Jacobian determinant of the reduced chart action of partial inversion on
symmetric matrix coordinates, using block triangularity of its derivative and explicit
coordinate formulas, getting a power of −i times a factor.
-/

module
public import P.AbelianHeights.R.ReducedChartPartialInversion
public import P.AbelianHeights.S.SymplecticGeneratorsOnSiegelSpace
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem det_eq_prod_diag_of_block_triangular {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem evaluationMatrix_add_single_some (x : ExtendedSymmetricIndex g → ℂ) (t : ℂ) (p : SymmetricIndex g) :
    symmetricMatrixOfCoordinates (x + t • Pi.single (some p) 1) = symmetricMatrixOfCoordinates x + t • symmetricDirection p := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem evaluationMatrix_add_single_none (x : ExtendedSymmetricIndex g → ℂ) (t : ℂ) :
    symmetricMatrixOfCoordinates (x + t • Pi.single none 1) = symmetricMatrixOfCoordinates x := by
  simp [symmetricMatrixOfCoordinates]

private theorem symmetricDirection_apply (p : SymmetricIndex g) (a c : Fin g) :
    symmetricDirection p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [symmetricDirection, Matrix.single_apply]

private theorem add_symmetricDirection_apply_of_ne (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : SymmetricIndex g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • symmetricDirection p) a c = τ a c := by
  simp [symmetricDirection_apply, h, h']

private theorem symmetricMatrixCoords_partialInversion (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : SymmetricIndex (g + 1)) :
    symmetricMatrixCoords (partialInversionMatrix τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [symmetricMatrixCoords, partialInversionMatrix, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem partialInversion_coords_congr {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : SymmetricIndex (g + 1)) (hCornerEq2 : σ 0 0 = τ 0 0) (hLeftEq5 : σ p.1.1 0 = τ p.1.1 0)
    (hTopEq7 : σ 0 p.1.2 = τ 0 p.1.2) (hEntryEq4 : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    symmetricMatrixCoords (partialInversionMatrix σ) p = symmetricMatrixCoords (partialInversionMatrix τ) p := by
  rw [symmetricMatrixCoords_partialInversion, symmetricMatrixCoords_partialInversion, hCornerEq2, hLeftEq5, hTopEq7, hEntryEq4]

private theorem evaluationMatrix_corner_ne_zero {y : ExtendedSymmetricIndex (g + 1) → ℂ} (hy : sourceSiegel (symmetricMatrixOfCoordinates y)) :
    symmetricMatrixOfCoordinates y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem neg_I_mul_corner_mem_slitPlane {y : ExtendedSymmetricIndex (g + 1) → ℂ} (hy : sourceSiegel (symmetricMatrixOfCoordinates y)) :
    -I * symmetricMatrixOfCoordinates y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem evaluationMatrix_entry_contDiff (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : ExtendedSymmetricIndex g → ℂ => symmetricMatrixOfCoordinates y i j) := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem reducedChartAction_contDiffOn :
    ContDiffOn ℂ ∞ (reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor) (siegelChartOpen (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : ExtendedSymmetricIndex (g + 1) → ℂ => symmetricMatrixOfCoordinates y i j)
      (siegelChartOpen (g + 1)) := fun i j => (evaluationMatrix_entry_contDiff i j).contDiffOn
  have h0 : ∀ y ∈ (siegelChartOpen (g + 1) : Set (ExtendedSymmetricIndex (g + 1) → ℂ)), symmetricMatrixOfCoordinates y 0 0 ≠ 0 :=
    fun y hy => evaluationMatrix_corner_ne_zero hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => neg_I_mul_corner_mem_slitPlane hy
    exact (contDiff_apply ℂ ℂ (none : ExtendedSymmetricIndex (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [reducedChartAction, Option.elim_some, symmetricMatrixCoords_partialInversion]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def coordBlockLevel : ExtendedSymmetricIndex (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def coordDegreeWeight (p : SymmetricIndex (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem sum_coordDegreeWeight : ∑ p : SymmetricIndex (g + 1), coordDegreeWeight p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : SymmetricIndex (g + 1), coordDegreeWeight p = ∑ p : SymmetricIndex (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem fderiv_single_apply_eq_deriv {F : (ExtendedSymmetricIndex (g + 1) → ℂ) → ExtendedSymmetricIndex (g + 1) → ℂ}
    {x : ExtendedSymmetricIndex (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : ExtendedSymmetricIndex (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : ExtendedSymmetricIndex (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : ExtendedSymmetricIndex (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem det_fderiv_reducedChartAction (x : siegelChartOpen (g + 1)) :
    LinearMap.det (fderiv ℂ (reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor) x.1 :
        (ExtendedSymmetricIndex (g + 1) → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex (g + 1) → ℂ) =
      (-I) ^ (g + 2) * partialInversionFactor (symmetricMatrixOfCoordinates x.1) ^ (2 * (g + 1) + 3) := by
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  have hF : DifferentiableAt ℂ (reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor) x.1 :=
    (reducedChartAction_contDiffOn.contDiffAt ((siegelChartOpen (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : symmetricMatrixOfCoordinates x.1 0 0 ≠ 0 := evaluationMatrix_corner_ne_zero hx
  have hnone : ∀ t : ℂ, reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * partialInversionFactor (symmetricMatrixOfCoordinates x.1) := by
    intro t
    simp [reducedChartAction, evaluationMatrix_add_single_none]
  have hsome : ∀ (t : ℂ) (p q : SymmetricIndex (g + 1)),
      reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor (x.1 + t • Pi.single (some q) 1) (some p) =
        symmetricMatrixCoords (partialInversionMatrix (symmetricMatrixOfCoordinates x.1 + t • symmetricDirection q)) p := by
    intro t p q
    simp [reducedChartAction, evaluationMatrix_add_single_some]
  rw [← LinearMap.det_toMatrix']
  rw [det_eq_prod_diag_of_block_triangular _ coordBlockLevel ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_single_apply_eq_deriv hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor
        (x.1 + t • Pi.single none 1) none) 0 = partialInversionFactor (symmetricMatrixOfCoordinates x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (partialInversionFactor (symmetricMatrixOfCoordinates x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : SymmetricIndex (g + 1), deriv (fun t : ℂ => reducedChartAction (g := g + 1) partialInversionMatrix
        partialInversionFactor (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (symmetricMatrixOfCoordinates x.1 0 0)⁻¹ ^ coordDegreeWeight p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [coordDegreeWeight]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => symmetricMatrixOfCoordinates x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (symmetricMatrixOfCoordinates x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(symmetricMatrixOfCoordinates x.1 0 0 + 2 * t)⁻¹ / 2)
              ((symmetricMatrixOfCoordinates x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [symmetricMatrixCoords_partialInversion, symmetricDirection_apply]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (symmetricMatrixOfCoordinates x.1 0 j + t) / symmetricMatrixOfCoordinates x.1 0 0)
              ((symmetricMatrixOfCoordinates x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (symmetricMatrixOfCoordinates x.1 0 j)).div_const (symmetricMatrixOfCoordinates x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [symmetricMatrixCoords_partialInversion, symmetricDirection_apply, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (symmetricMatrixOfCoordinates x.1 i i + 2 * t - symmetricMatrixOfCoordinates x.1 i 0 * symmetricMatrixOfCoordinates x.1 0 i / symmetricMatrixOfCoordinates x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (symmetricMatrixOfCoordinates x.1 i i)).sub_const
              (symmetricMatrixOfCoordinates x.1 i 0 * symmetricMatrixOfCoordinates x.1 0 i / symmetricMatrixOfCoordinates x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [symmetricMatrixCoords_partialInversion, symmetricDirection_apply, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              symmetricMatrixOfCoordinates x.1 i j + t - symmetricMatrixOfCoordinates x.1 i 0 * symmetricMatrixOfCoordinates x.1 0 j / symmetricMatrixOfCoordinates x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (symmetricMatrixOfCoordinates x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [symmetricMatrixCoords_partialInversion, symmetricDirection_apply, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, sum_coordDegreeWeight]
    have hf2 : partialInversionFactor (symmetricMatrixOfCoordinates x.1) ^ 2 = (-I * symmetricMatrixOfCoordinates x.1 0 0)⁻¹ := by
      rw [partialInversionFactor, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show partialInversionFactor (symmetricMatrixOfCoordinates x.1) ^ (2 * (g + 1) + 3) =
      partialInversionFactor (symmetricMatrixOfCoordinates x.1) * (partialInversionFactor (symmetricMatrixOfCoordinates x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(partialInversionFactor (symmetricMatrixOfCoordinates x.1) * (symmetricMatrixOfCoordinates x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q hA hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderiv_single_apply_eq_deriv hF]
    suffices h : (fun t : ℂ => reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor
        (x.1 + t • Pi.single q 1) o) = fun _ => reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl hA
      | some p => simp [reducedChartAction, evaluationMatrix_add_single_none]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have hALeC : a ≤ c := hac
      cases o with
      | none =>
        simp only [coordBlockLevel] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have hCornerEq2 : (symmetricMatrixOfCoordinates x.1 + t • symmetricDirection ⟨(a, c), hac⟩) 0 0 = symmetricMatrixOfCoordinates x.1 0 0 :=
          add_symmetricDirection_apply_of_ne _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [reducedChartAction, evaluationMatrix_add_single_some, partialInversionFactor, hCornerEq2]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have hPairNe : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact hA rfl
        simp only [coordBlockLevel] at hb
        rw [hsome, show reducedChartAction (g := g + 1) partialInversionMatrix partialInversionFactor x.1 (some ⟨(i, j), hij⟩) =
          symmetricMatrixCoords (partialInversionMatrix (symmetricMatrixOfCoordinates x.1)) ⟨(i, j), hij⟩ from rfl]
        apply partialInversion_coords_congr <;>
          apply add_symmetricDirection_apply_of_ne <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb hPairNe hALeC hij' ⊢ <;>
          split_ifs at hb <;> omega

end ArithmeticCore.AbelianHeights2
