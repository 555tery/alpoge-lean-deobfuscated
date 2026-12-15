/- Reading edition
Proves that point evaluation respects ring operations and determinants on its domain,
vanishes outside it and preserves division by elements with nonzero value at local points.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open StatementData NumberField MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7

section Val
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem17 {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, hf]

theorem val_eq_zero_of_not_mem {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [ArithmeticCore.V.RationalPoint2.val, hf]

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem17 z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem17 z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem mem_and_val_add {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [val_eq_phi_of_mem17 z (z.A.add_mem hf hg), val_eq_phi_of_mem17 z hf, val_eq_phi_of_mem17 z hg, ← map_add]; rfl

theorem mem_and_val_mul {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [val_eq_phi_of_mem17 z (z.A.mul_mem hf hg), val_eq_phi_of_mem17 z hf, val_eq_phi_of_mem17 z hg, ← map_mul]; rfl

theorem val_neg2 {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [val_eq_phi_of_mem17 z (z.A.neg_mem hf), val_eq_phi_of_mem17 z hf, ← map_neg]; rfl

theorem val_sub14 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [val_eq_phi_of_mem17 z (z.A.sub_mem hf hg), val_eq_phi_of_mem17 z hf, val_eq_phi_of_mem17 z hg, ← map_sub]; rfl

theorem val_int_cast4 (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_phi_of_mem17 z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem val_pow2 {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [val_eq_phi_of_mem17 z (z.A.pow_mem hf n), val_eq_phi_of_mem17 z hf, ← map_pow]; rfl

theorem val_sum7 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      mem_and_val_add z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem val_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_one2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      mem_and_val_mul z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem det_mem2 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem val_det8 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [val_eq_phi_of_mem17 z (det_mem2 z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, det_mem2 z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ArithmeticCore.V.RationalPoint2.val, dif_pos (hM i j)]; rfl

theorem val_inv_properties (hz : InvMemOfValNeZero z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have hfNeZero2 : f ≠ 0 := by rintro rfl; exact h0 (val_zero2 z)
  rw [← mem_and_val_mul z hi hf, inv_mul_cancel₀ hfNeZero2, val_one2]

theorem div_mem_and_val_div5 (hz : InvMemOfValNeZero z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, hWitness⟩ := val_inv_properties z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [mem_and_val_mul z hf hi, hWitness]⟩

end Val
end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
