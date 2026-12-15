/- Reading edition
Uses nondegeneracy of the trace form on a normalized Lie algebra to build integral
orthogonal projections and show they are symmetric and commute with the complex structure
commutator.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma to_real_mem_realSpan2 {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma map_J_real : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma isInfSymplectic_to_real {A : MatrixFamily g ℚ} (h : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold IsInfinitesimallySymplectic toR
  rw [← map_J_real]
  exact e

private lemma realSpan_isInfSymplectic2 {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) : ∀ Y ∈ project2 𝔩, IsInfinitesimallySymplectic Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact isInfSymplectic_to_real (h A hA)
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma commutator_mem_realSpan {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ Y ∈ project2 𝔩, hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma conj_complexStructure_mem {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ Y ∈ project2 𝔩, hcLe2 τ * Y * hcLe2 τ ∈ project2 𝔩 := by
  intro Y hY
  have hIndexJ : hcLe2 τ * hcLe2 τ = -1 := ((complex_structure_properties g).1 τ h.1).1
  have e : hcLe2 τ * Y * hcLe2 τ = -Y - (1 / 2 : ℝ) •
      (hcLe2 τ * (hcLe2 τ * Y - Y * hcLe2 τ) - (hcLe2 τ * Y - Y * hcLe2 τ) * hcLe2 τ) := by
    have e1 : hcLe2 τ * (hcLe2 τ * Y - Y * hcLe2 τ) - (hcLe2 τ * Y - Y * hcLe2 τ) * hcLe2 τ =
        (hcLe2 τ * hcLe2 τ) * Y - (2 : ℝ) • (hcLe2 τ * Y * hcLe2 τ) + Y * (hcLe2 τ * hcLe2 τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, hIndexJ, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (commutator_mem_realSpan h _ (commutator_mem_realSpan h Y hY)))

private lemma trace_pos_of_posDef2 {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma trace_form_pos {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {Y : MatrixFamily g ℝ} (hY : IsInfinitesimallySymplectic Y)
    (h0 : Y ≠ 0) : 0 < (Y * (hcLe2 τ * Y * hcLe2 τ)).trace := by
  obtain ⟨hSymm, -, hq, -⟩ := (complex_structure_properties g).1 τ hτ
  have hJSquared : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, hJSquared]
    simp
  have hInvEq : extendModuli τ * (-(hcLe2 τ * J (Fin g) ℝ)) = 1 := by
    rw [extendModuli, neg_mul_neg, mul_assoc, ← mul_assoc (hcLe2 τ), hSymm, neg_one_mul, mul_neg, hJSquared, neg_neg]
  have hP : (extendModuli τ)⁻¹ = -(hcLe2 τ * J (Fin g) ℝ) := inv_eq_right_inv hInvEq
  have hInvMem := hq.inv
  rw [hP] at hInvMem
  have e : Y * (-(hcLe2 τ * J (Fin g) ℝ)) * Yᵀ * extendModuli τ =
      Y * (hcLe2 τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * hcLe2 τ) := by
    simp only [extendModuli, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact trace_pos_of_posDef2 hInvMem hq h0

private lemma realSpan_trace_nondegenerate {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ Y ∈ project2 𝔩, (∀ Z ∈ project2 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY hDataZ
  by_contra h0
  have hpos := trace_form_pos h.1 (realSpan_isInfSymplectic2 h.2.1 Y hY) h0
  rw [hDataZ _ (conj_complexStructure_mem h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma trace_to_real3 (M : MatrixFamily g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma trace_nondegenerate {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have hDataZ : ∀ Z ∈ project2 𝔩, (toR A * Z).trace = 0 := by
    intro Z hDataZ
    induction hDataZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, trace_to_real3, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := realSpan_trace_nondegenerate h _ (to_real_mem_realSpan2 hA) hDataZ
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def traceForm5 (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : MatrixFamily g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma exists_orthogonal_projection {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : MatrixFamily g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (traceForm5 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [traceForm5] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (traceForm5 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [traceForm5, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma exists_common_denominator35 {ι : Type} [Fintype ι] (P : ι → MatrixFamily g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : MatrixFamily g ℤ, intToRat B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [intToRat, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma isCellProjection_of_basis {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : SymplecticIndex g × SymplecticIndex g → MatrixFamily g ℤ)
    (hB : ∀ q, intToRat (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • intToRat (single q.1 q.2 1) - intToRat (B q)) * Y).trace = 0) :
    IsCellProjection 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : intToRat (map_mem2 (fun p q => B q p.1 p.2) A) = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • intToRat (B q) := by
    ext i j
    simp [map_mem2, intToRat, Matrix.sum_apply, mul_comm]
  have hA : intToRat A = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • intToRat (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [intToRat]
    · rintro q - hq
      have hNotEq : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [intToRat, hNotEq]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • intToRat A - intToRat (map_mem2 (fun p q => B q p.1 p.2) A) =
      ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • ((N : ℚ) • intToRat (single q.1 q.2 1) - intToRat (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma apply_eq_sum {R : Type} [CommRing R] (w : TensorMatrix g R) (Y : MatrixFamily g R) :
    map_mem2 w Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [map_mem2, Matrix.sum_apply, mul_comm]

private lemma apply_single2 {R : Type} [CommRing R] (w : TensorMatrix g R) (q : SymplecticIndex g × SymplecticIndex g) :
    map_mem2 w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [map_mem2, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma matrix_eq_sum_single2 {R : Type} [CommRing R] (Y : MatrixFamily g R) :
    Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma toR_intToRat_eq_intMatrixToReal2 (M : MatrixFamily g ℤ) : toR (intToRat M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, intToRat]

private lemma toR_mul2 (M M' : MatrixFamily g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma projection_mem_realSpan {𝔩 : Lie g} {N : ℕ} {v : TensorMatrix g ℤ} (hWitness : IsCellProjection 𝔩 N v) (Y : MatrixFamily g ℝ) :
    map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y ∈ project2 𝔩 := by
  rw [apply_eq_sum]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := to_real_mem_realSpan2 (hWitness.2 (single q.1 q.2 1)).1
  rw [toR_intToRat_eq_intMatrixToReal2, apply_single2] at h
  convert h using 1
  ext i j
  simp

private lemma projection_orthogonal2 {𝔩 : Lie g} {N : ℕ} {v : TensorMatrix g ℤ} (hWitness : IsCellProjection 𝔩 N v) (Y : MatrixFamily g ℝ) :
    ∀ Z ∈ project2 𝔩, (((N : ℝ) • Y - map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z hDataZ
  induction hDataZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have hCoordEq : ∀ q : SymplecticIndex g × SymplecticIndex g,
        toR ((N : ℚ) • intToRat (single q.1 q.2 1) - intToRat (map_mem2 v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [apply_single2]
      ext i j
      simp only [toR, intToRat, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 •
        toR ((N : ℚ) • intToRat (single q.1 q.2 1) - intToRat (map_mem2 v (single q.1 q.2 1))) := by
      rw [apply_eq_sum]
      conv_lhs => arg 1; arg 2; rw [matrix_eq_sum_single2 Y]
      simp only [hCoordEq, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← toR_mul2, trace_to_real3, (hWitness.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma trace_commutator_neg (A B C : MatrixFamily g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma trace_commutator_assoc2 (A B C : MatrixFamily g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (MatrixFamily g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : MatrixFamily g ℝ → MatrixFamily g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (hTrace10 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem hTrace10

private lemma projection_eq_smul_of_mem (Y : MatrixFamily g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (hTrace10 Y))).symm

omit hnd in
private lemma projection_trace_symm (hN : N ≠ 0) (Y Z : MatrixFamily g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := hTrace10 Z (e Y) (hmem Y)
  have h2 := hTrace10 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma projection_commutator {J : MatrixFamily g ℝ} (hIndexJ : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : MatrixFamily g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (hIndexJ _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z hDataZ => ?_)
  have a1 := hTrace10 (J * Y - Y * J) Z hDataZ
  have a2 := hTrace10 Y _ (hIndexJ Z hDataZ)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, trace_commutator_neg J Y Z, trace_commutator_neg J (e Y) Z, ← a2]
  ring

private lemma centralizer_correction (hN : N ≠ 0) (hBracket7 : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : MatrixFamily g ℝ} (hIndexJ : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hTraceZero4 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z hDataZ
    rw [hW, smul_mul_assoc, trace_smul, hTrace10 J Z hDataZ, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z hDataZ => ?_), hTraceZero4 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (hIndexJ Y hY) (hBracket7 _ hA Y hY)
  · rw [trace_commutator_assoc2]
    exact hTraceZero4 _ (hBracket7 Y hY Z hDataZ)

end Abstract

theorem projection_structure_bounds : SpecialLieStructure := by
  intro g 𝔩 τ h
  have hnd := realSpan_trace_nondegenerate h
  have hBracket7 : ∀ Y ∈ project2 𝔩, ∀ Z ∈ project2 𝔩, Y * Z - Z * Y ∈ project2 𝔩 := ((estimates3 g).2.2 𝔩).2.2.1
  have hiff : ∀ N, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N ↔ ∃ v, IsCellProjection 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : SymplecticIndex g × SymplecticIndex g => hD (single q.1 q.2 1)
      exact ⟨_, isCellProjection_of_basis hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, hWitness⟩
      exact ⟨hN, fun A => ⟨map_mem2 v A, hWitness A⟩⟩
  have hex : ∃ N, PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N := by
    choose P hP hPderivDegree using fun q : SymplecticIndex g × SymplecticIndex g => exists_orthogonal_projection (trace_nondegenerate h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := exists_common_denominator35 P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, isCellProjection_of_basis hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : intToRat (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [intToRat, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, hPderivDegree q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have hCastNeZero : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨conj_complexStructure_mem h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • map_mem2 (v₀.map (Int.cast : ℤ → ℝ)) (hcLe2 τ),
      Submodule.smul_mem _ _ (projection_mem_realSpan hv₀ _),
      centralizer_correction hnd (projection_mem_realSpan hv₀) (projection_orthogonal2 hv₀) hCastNeZero hBracket7 (commutator_mem_realSpan h)⟩, ?_⟩
  intro N v hWitness
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hWitness.1.ne'
  exact ⟨projection_mem_realSpan hWitness, projection_eq_smul_of_mem hnd (projection_mem_realSpan hWitness) (projection_orthogonal2 hWitness),
    projection_trace_symm (projection_mem_realSpan hWitness) (projection_orthogonal2 hWitness) hN,
    projection_commutator hnd (projection_mem_realSpan hWitness) (projection_orthogonal2 hWitness) (commutator_mem_realSpan h)⟩

end Siegel2
