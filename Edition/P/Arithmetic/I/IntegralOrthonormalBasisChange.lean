/- Reading edition
Shows orthonormal families spanning the same space as a basis, rewrites matrix linear
combinations, and produces an integral change of basis matrix making a family orthonormal
with integral coordinates.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem IsOrthonormal2.smul_of_valuation_eq_one {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : Fin r → V} (hf : IsOrthonormal2 b ν f) {d : Fin r → Ω}
    (hd : ∀ i, b (d i) = 1) : IsOrthonormal2 b ν fun i => d i • f i := by
  intro a
  have hs : ∑ i, a i • d i • f i = ∑ i, (a i * d i) • f i := by simp only [smul_smul]
  rw [hs, hf]
  simp only [map_mul, hd, mul_one]

theorem span_range_eq_of_orthonormal {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f e : Fin r → V} (hf : IsOrthonormal2 b ν f)
    (he : LinearIndependent Ω e) (hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) :
    Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) := by
  have : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range _)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) ?_
  rw [finrank_span_eq_card hf.linear_independent2, finrank_span_eq_card he]

theorem sum_smul_matrix_sum (H : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (a : Fin r → Ω) :
    ∑ i, a i • ∑ l, H i l • e l = ∑ l, (∑ i, a i * H i l) • e l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]
  {r : ℕ}

theorem exists_integral_orthonormal_matrix (N : FiniteIntermediateField L t) (hD : AdelicNormProperties L t V V V) {ν : NormalizedPlace L t → V → ℝ≥0}
    {e : Fin r → V} (b : NormalizedPlace L t) (hind : LinearIndependent Ω e) (hSections6 : IsGaloisEquivariantNormFamily N ν e)
    (hSpan42 : HasOrthogonalBasis b.1 (ν b) (Submodule.span Ω (Set.range e)))
    (hValueMem4 : ∀ v ∈ intermediateFieldSpan N e, ∃ c ∈ N.1, ν b v = b.1 c) :
    ∃ H : Matrix (Fin r) (Fin r) Ω, (∀ i l, H i l ∈ N.1) ∧ IsOrthonormal2 b.1 (ν b) fun i => ∑ l, H i l • e l := by
  obtain ⟨g, c, hg, hNear⟩ := hD.exists_bounded_basis2 N ν r e b hind hSections6 hSpan42
  choose c' hcPrimeMem4 hChartSpec8 using fun i => hValueMem4 (∑ l, g i l • e l) ⟨g i, fun l => hg i l, rfl⟩
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hNear.apply i
    simp only [h, zero_smul, hNear.apply_zero2] at h1
    exact zero_ne_one h1
  have hWitness : ∀ i, b.1 (c' i) = (b.1 (c i))⁻¹ := by
    intro i
    have hs : ∑ l, g i l • e l = (c i)⁻¹ • (c i • ∑ l, g i l • e l) := (inv_smul_smul₀ (hc0 i) _).symm
    rw [← hChartSpec8 i, hs, hNear.smul _ (Submodule.subset_span ⟨i, rfl⟩), hNear.apply i, mul_one, Valuation.map_inv]
  have hcPrime : ∀ i, c' i ≠ 0 := by
    intro i h
    have h1 := hWitness i
    rw [h, Valuation.map_zero] at h1
    exact (inv_ne_zero ((b.1.ne_zero_iff).mpr (hc0 i))) h1.symm
  refine ⟨Matrix.of fun i l => (c' i)⁻¹ * g i l, fun i l => mul_mem (inv_mem (hcPrimeMem4 i)) (hg i l), ?_⟩
  have hf : (fun i => ∑ l, Matrix.of (fun i l => (c' i)⁻¹ * g i l) i l • e l) =
      fun i => ((c' i)⁻¹ * (c i)⁻¹) • (c i • ∑ l, g i l • e l) := by
    funext i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one, Finset.smul_sum]
    simp only [Matrix.of_apply, smul_smul]
  rw [hf]
  refine IsOrthonormal2.smul_of_valuation_eq_one hNear fun i => ?_
  rw [map_mul, Valuation.map_inv, Valuation.map_inv, hWitness i, inv_inv]
  exact mul_inv_cancel₀ ((b.1.ne_zero_iff).mpr (hc0 i))

theorem IsGaloisEquivariantNormFamily.matrix_linear_combination {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {e : Fin r → V} (hSections6 : IsGaloisEquivariantNormFamily N ν e)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) : IsGaloisEquivariantNormFamily N ν fun i => ∑ l, H i l • e l := by
  intro γ b b' hm a
  rw [sum_smul_matrix_sum, sum_smul_matrix_sum, hSections6 γ b b' hm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact γ.commutes ⟨H i l, hH i l⟩

theorem exists_integral_coords_of_mem (N : FiniteIntermediateField L t) {e : Fin r → V} {H : Matrix (Fin r) (Fin r) Ω}
    (hH : ∀ i l, H i l ∈ N.1) (hli : LinearIndependent Ω fun i => ∑ l, H i l • e l) {v : V}
    (hWitness : v ∈ intermediateFieldSpan N e) : ∃ a : Fin r → Ω, (∀ i, a i ∈ N.1) ∧ v = ∑ i, a i • ∑ l, H i l • e l := by
  obtain ⟨g, hg, rfl⟩ := hWitness
  let φ : N.1 →+* Ω := N.1.val.toRingHom
  let LocalModels : Matrix (Fin r) (Fin r) N.1 := Matrix.of fun i l => ⟨H i l, hH i l⟩
  have hMapEq12 : LocalModels.map φ = H := by
    ext i l
    rfl
  have hDetAux4 : H.det ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hx0
    funext i
    refine Fintype.linearIndependent_iff.mp hli x ?_ i
    rw [sum_smul_matrix_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := congrFun hx l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have hDetAux3 : LocalModels.det ≠ 0 := by
    intro h
    apply hDetAux4
    rw [← hMapEq12]
    have := RingHom.map_det φ LocalModels
    rw [h, map_zero] at this
    exact this.symm
  let G : Matrix (Fin r) (Fin r) Ω := LocalModels⁻¹.map φ
  have hGH : G * H = 1 := by
    rw [← hMapEq12, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetAux3)]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  refine ⟨fun i => ∑ l, g l * G l i, fun i => sum_mem fun l _ => mul_mem (hg l) (LocalModels⁻¹ l i).2, ?_⟩
  rw [sum_smul_matrix_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hm : ∑ i, (∑ l, g l * G l i) * H i m = ∑ l, g l * (G * H) l m := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hm, hGH]
  simp [Matrix.one_apply]

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction
