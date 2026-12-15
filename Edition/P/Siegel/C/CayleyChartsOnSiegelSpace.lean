/- Reading edition
Develops a Cayley-type coordinate centered at a base point, identifying Siegel space with
a convex, relatively open matrix disk of symmetric matrices, with mutually inverse
continuous coordinate maps.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs

set_option autoImplicit false
namespace Siegel2

open Matrix Complex
open scoped ComplexOrder

section DyadicBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem posDef_ofReal_map_iff {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have hOfRealSemiconjStar : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ hOfRealSemiconjStar] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have hSqrtMulSqrt : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have hSqrtConjTranspose : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have hMapOfRealEqMul : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ hOfRealSemiconjStar, hSqrtConjTranspose]
      conv_lhs => rw [← hSqrtMulSqrt]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have hMapOfRealPosSemidef : (A.map ofReal).PosSemidef := by
      rw [hMapOfRealEqMul]; exact posSemidef_conjTranspose_mul_self _
    rw [hMapOfRealPosSemidef.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem isOpen_posDef_of_continuous {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have hEventuallyOnSphere : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v hWitness => ?_
    have hVNeZero : v ≠ 0 := by
      rintro rfl
      simp at hWitness
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos hVNeZero)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine hEventuallyOnSphere.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v hWitness => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hWitness
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have hQuadFormRePos : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨hQuadFormRePos, ?_⟩
  have hQuadFormImEqZero := (hH x).im_star_dotProduct_mulVec_self v
  simpa using hQuadFormImEqZero.symm

omit [DecidableEq n] in
private theorem star_dot_conjTranspose_mulVec (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem isUnit_of_kernel_null_posDef {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra hNonzero
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hNonzero)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem ofReal_map_isHermitian_of_symm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem ofReal_map_inverse_mul {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end DyadicBounds

variable {g : ℕ}

private theorem sub_conj_eq_two_I_im (τ : CoordinateFamily g) : τ - conjugateTauMatrix τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [conjugateTauMatrix, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem conjTranspose_eq_conj_of_symm {τ : CoordinateFamily g} (hτ : τ.IsSymm) : τᴴ = conjugateTauMatrix τ := by
  ext i j
  simp [conjugateTauMatrix, conjTranspose_apply, hτ.apply i j]

private theorem conj_isSymm_of_symm {τ : CoordinateFamily g} (hτ : τ.IsSymm) : (conjugateTauMatrix τ).IsSymm := by
  ext i j
  simp [conjugateTauMatrix, hτ.apply i j]

private theorem conj_conjTranspose_of_symm {τ : CoordinateFamily g} (hτ : τ.IsSymm) : (conjugateTauMatrix τ)ᴴ = τ := by
  ext i j
  simp [conjugateTauMatrix, conjTranspose_apply, hτ.apply i j]

private theorem im_isSymm_of_symm {τ : CoordinateFamily g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem inv_sub_conj_eq {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) :
    (τ₀ - conjugateTauMatrix τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have holomorphic_det2 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [sub_conj_eq_two_I_im]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (ofReal_map_inverse_mul holomorphic_det2).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem disk_form_shift_identity {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (s : CoordinateFamily g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) - ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) := by
  have holomorphic_det2 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := ofReal_map_inverse_mul holomorphic_det2
  have hHermitian : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    ofReal_map_isHermitian_of_symm (im_isSymm_of_symm h₀.1).inv
  have hleft : ∀ M : CoordinateFamily g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [inv_sub_conj_eq h₀]
  simp only [conjTranspose_add, conjTranspose_smul, hHermitian, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem im_sum_eq_sub_conj_imaginary {τ₀ τ : CoordinateFamily g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - conjugateTauMatrix τ₀)ᴴ - (τ - conjugateTauMatrix τ₀)) := by
  rw [conjTranspose_sub, conjTranspose_eq_conj_of_symm hτ, conj_conjTranspose_of_symm h₀]
  have e : conjugateTauMatrix τ - τ₀ - (τ - conjugateTauMatrix τ₀) = -((τ - conjugateTauMatrix τ) + (τ₀ - conjugateTauMatrix τ₀)) := by abel
  rw [e, sub_conj_eq_two_I_im, sub_conj_eq_two_I_im, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem inverse_imag_part_identity {τ₀ τ : CoordinateFamily g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - conjugateTauMatrix τ₀).det) :
    (I / 2) • ((τ - conjugateTauMatrix τ₀)⁻¹ - ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ) -
        ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - conjugateTauMatrix τ₀)⁻¹ =
      ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - conjugateTauMatrix τ₀)⁻¹ := by
  have hMulInvEqOne : (τ - conjugateTauMatrix τ₀) * (τ - conjugateTauMatrix τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ * (τ - conjugateTauMatrix τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, hMulInvEqOne, conjTranspose_one]
  have hsum : ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - conjugateTauMatrix τ₀)⁻¹ +
      ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - conjugateTauMatrix τ₀)⁻¹ =
      (I / 2) • ((τ - conjugateTauMatrix τ₀)⁻¹ - ((τ - conjugateTauMatrix τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, im_sum_eq_sub_conj_imaginary h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, hMulInvEqOne, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem im_ofReal_posDef {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : ((τ.map im).map ofReal).PosDef :=
  posDef_ofReal_map_iff.mpr hτ.2

private theorem isUnit_det_sub_conj {τ₀ τ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (hτ : τ ∈ siegelProof g) :
    IsUnit (τ - conjugateTauMatrix τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine isUnit_of_kernel_null_posDef ((im_ofReal_posDef hτ).add (im_ofReal_posDef h₀)) fun v hWitness => ?_
  rw [im_sum_eq_sub_conj_imaginary h₀.1 hτ.1, smul_mulVec, sub_mulVec, hWitness, sub_zero, dotProduct_smul,
    star_dot_conjTranspose_mulVec, hWitness, star_zero, zero_dotProduct, smul_zero]

private theorem isUnit_det_disk_shift {τ₀ s : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (hs : s ∈ additional_joint_input_proof τ₀) :
    IsUnit ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [disk_form_shift_identity h₀] at hP
  refine isUnit_of_kernel_null_posDef hP fun v hWitness => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hWitness,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    star_dot_conjTranspose_mulVec, hWitness]
  simp

private theorem coordinate_maps_into_disk {τ₀ τ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (hτ : τ ∈ siegelProof g) :
    co τ₀ τ ∈ additional_joint_input_proof τ₀ ∧ sliceToPoint τ₀ (co τ₀ τ) = τ := by
  have hu := isUnit_det_sub_conj h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (conj_isSymm_of_symm h₀.1)).inv.sub (h₀.1.sub (conj_isSymm_of_symm h₀.1)).inv
  have hz : (τ₀ - conjugateTauMatrix τ₀)⁻¹ + co τ₀ τ = (τ - conjugateTauMatrix τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [disk_form_shift_identity h₀, hz, inverse_imag_part_identity h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - conjugateTauMatrix τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (im_ofReal_posDef hτ)
  · rw [sliceToPoint, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem inverse_coordinate_maps_into_domain {τ₀ s : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) (hs : s ∈ additional_joint_input_proof τ₀) :
    sliceToPoint τ₀ s ∈ siegelProof g ∧ co τ₀ (sliceToPoint τ₀ s) = s := by
  have hz := isUnit_det_disk_shift h₀ hs
  have hsub : sliceToPoint τ₀ s - conjugateTauMatrix τ₀ = ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s)⁻¹ := by
    rw [sliceToPoint]
    abel
  have hInvAddSymm : ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (conj_isSymm_of_symm h₀.1)).inv.add hs.1
  have hTransformSymm : (sliceToPoint τ₀ s).IsSymm := (conj_isSymm_of_symm h₀.1).add hInvAddSymm.inv
  have hu : IsUnit (sliceToPoint τ₀ s - conjugateTauMatrix τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := inverse_imag_part_identity h₀.1 hTransformSymm hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [disk_form_shift_identity h₀, key] at hM
  refine ⟨⟨hTransformSymm, posDef_ofReal_map_iff.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem disk_convex {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) : Convex ℝ (additional_joint_input_proof τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hImInvDiff : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [hImInvDiff]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (im_ofReal_posDef h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem disk_relatively_open {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) :
    ∃ O, IsOpen O ∧ additional_joint_input_proof τ₀ = O ∩ {s | s.IsSymm} := by
  have hHermitian : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    ofReal_map_isHermitian_of_symm (im_isSymm_of_symm h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, isOpen_posDef_of_continuous ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (im_ofReal_posDef h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, hHermitian]
    norm_num
  · ext s
    simp only [additional_joint_input_proof, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem continuousOn_cayley_coordinate {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) :
    ContinuousOn (co τ₀) (siegelProof g) := by
  intro τ hτ
  have holomorphic_det2 := isUnit_det_sub_conj h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - conjugateTauMatrix τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ holomorphic_det2.ne_zero
  have hsub : ContinuousAt (fun x : CoordinateFamily g => x - conjugateTauMatrix τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : CoordinateFamily g => x - conjugateTauMatrix τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem continuousOn_inverse_coordinate {τ₀ : CoordinateFamily g} (h₀ : τ₀ ∈ siegelProof g) :
    ContinuousOn (sliceToPoint τ₀) (additional_joint_input_proof τ₀) := by
  intro s hs
  have holomorphic_det2 := isUnit_det_disk_shift h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - conjugateTauMatrix τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ holomorphic_det2.ne_zero
  have hContinuousAtShift : ContinuousAt (fun x : CoordinateFamily g => (τ₀ - conjugateTauMatrix τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : CoordinateFamily g => (τ₀ - conjugateTauMatrix τ₀)⁻¹ + x) hinv hContinuousAtShift)).continuousWithinAt

theorem cayley_chart_properties : SiegelCoordinateChart := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => coordinate_maps_into_disk h₀ hτ,
    fun s hs => ⟨(inverse_coordinate_maps_into_domain h₀ hs).1, (inverse_coordinate_maps_into_domain h₀ hs).2,
      (isUnit_iff_ne_zero.mp (isUnit_det_disk_shift h₀ hs))⟩,
    sub_self _, disk_convex h₀, disk_relatively_open h₀, continuousOn_cayley_coordinate h₀, continuousOn_inverse_coordinate h₀⟩

end Siegel2
