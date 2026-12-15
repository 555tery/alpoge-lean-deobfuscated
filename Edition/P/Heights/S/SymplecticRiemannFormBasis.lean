/- Reading edition
Shows that the imaginary part of a positive definite Hermitian form is an alternating
nondegenerate real form, then derives a symplectic lattice basis and a normalized period
matrix representation for the lattice.
-/

import P.AdditionalResults.S.SymplecticBasisForAlternatingLattices
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.SymplecticRiemannFormBasis
open Matrix ThetaArithmetic.T Transcendence.K
open scoped ComplexOrder
variable {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ}

theorem exists_nondegenerate_alternating_im_form (h : H.PosDef) : ∃ B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ, (∀ z y, (hermitianForm H z y).im = B z y) ∧ (∀ z y, B z y = -B y z) ∧ ∀ z, B z = 0 → z = 0 := by
  refine ⟨LinearMap.mk₂ ℝ (fun z y => (hermitianForm H z y).im) (fun a b c => by simp [hermitianForm, mulVec_add]) (fun r a b => by simp [hermitianForm, mulVec_smul])
    (fun a b c => by simp [hermitianForm]) fun r a b => by simp [hermitianForm], fun _ _ => rfl, fun z y => ?_, fun z o => by_contra fun n => (h.re_dotProduct_pos n).ne' ?_⟩
  · show (hermitianForm H z y).im = -(hermitianForm H y z).im
    rw [hermitianForm, hermitianForm, star_dotProduct, star_mulVec, h.1.eq, ← dotProduct_mulVec]
    rfl
  · simpa [hermitianForm] using LinearMap.congr_fun o (Complex.I • z)
theorem exists_symplectic_lattice_basis (k : IsFullLattice2 Λ) {B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} (alt : ∀ z y, B z y = -B y z) (nd : ∀ z, B z = 0 → z = 0) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, B l l' = n) :
    ∃ (e f : Fin g → Fin g → ℂ) (d : Fin g → ℕ), (∀ i, e i ∈ Λ ∧ f i ∈ Λ ∧ d i ≠ 0) ∧ (∀ i j, B (e i) (e j) = 0 ∧ B (f i) (f j) = 0 ∧ B (e i) (f j) = if i = j then (d i : ℝ) else 0) ∧
      ∀ w ∈ Λ, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  have := ZLattice.module_finite ℝ Λ.toIntSubmodule
  have := ZLattice.module_free ℝ Λ.toIntSubmodule
  choose n hn using fun l l' : Λ.toIntSubmodule => int l l.2 l' l'.2
  have j := Int.cast_injective (α := ℝ)
  obtain ⟨β, hβ⟩ : ∃ β : Λ.toIntSubmodule →ₗ[ℤ] Λ.toIntSubmodule →ₗ[ℤ] ℤ, ∀ u v, B u.1 v.1 = β u v :=
    ⟨LinearMap.mk₂ ℤ n (fun a b c => j (by simp [← hn])) (fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]))
      (fun a b c => j (by simp [← hn])) fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]), hn⟩
  obtain ⟨e, f, d, d0, hIdem4, decodeCentered, decodeShift, sp⟩ := Jacobian2.J.exists_symplectic_basis_of_nondegenerate (β := β) (g := g) (fun u v => j (by rw [Int.cast_neg, ← hβ, ← hβ, alt]))
    (fun u o => Subtype.ext (nd _ (LinearMap.ext_on k.2 fun v m => (hβ u ⟨v, m⟩).trans (by simp [o]))))
    (by rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fin_fun])
  refine ⟨fun i => e i, fun i => f i, d, fun i => ⟨(e i).2, (f i).2, d0 i⟩, fun i j => ⟨by simp [hβ, hIdem4], by simp [hβ, decodeCentered], by simp [hβ, decodeShift]⟩, fun w m => ?_⟩
  obtain ⟨a, b, p⟩ := sp ⟨w, m⟩
  exact ⟨a, b, (congrArg Subtype.val p).trans (by rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]; rfl)⟩
theorem conjTranspose_mul_transpose_apply (a c : Fin g → Fin g → ℂ) (i j : Fin g) : (((of a)ᵀ)ᴴ * H * (of c)ᵀ) i j = hermitianForm H (c j) (a i) := by rw [Matrix.mul_assoc]; rfl
theorem transpose_mulVec_eq_sum_real_smul (a : Fin g → Fin g → ℂ) (x : Fin g → ℝ) : (of a)ᵀ *ᵥ hcLe2 x = ∑ i, x i • a i := funext fun k => by simp [mulVec, dotProduct, hcLe2, mul_comm]
theorem reduction_main (k : IsFullLattice2 Λ) (h : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianForm H l l').im = n) : ∃ (e f : Fin g → Fin g → ℂ) (n : ℕ) (T : V (Fin g) → Fin g → ℂ),
    (of f)ᵀ.det ≠ 0 ∧ CellAssignment ((of f)ᵀ⁻¹ * (of e)ᵀ) ∧ n ≠ 0 ∧ (∀ a, (of f)ᵀ *ᵥ remaining_condition ((of f)ᵀ⁻¹ * (of e)ᵀ) a = T a) ∧ (∀ a, T a ∈ Λ → a ∈ standardLattice2 g) ∧ (∀ a ∈ standardLattice2 g, T (n • a) ∈ Λ) ∧
      ∀ a b, sym a b = (hermitianForm H (T a) (T b)).im := by
  obtain ⟨B, hB, alt, nd⟩ := exists_nondegenerate_alternating_im_form h
  obtain ⟨e, f, d, m, p, sp⟩ := exists_symplectic_lattice_basis k alt nd fun l a l' b => hB l l' ▸ int l a l' b
  have d0 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (m i).2.2
  obtain ⟨f', hf'⟩ : ∃ f' : Fin g → Fin g → ℂ, ∀ i, f' i = (d i : ℝ)⁻¹ • f i := ⟨_, fun _ => rfl⟩
  have decodeCentered : ∀ i j, B (f' i) (f' j) = 0 := fun i j => by simp only [hf', map_smul, LinearMap.smul_apply, (p i j).2.1, smul_zero]
  have decodeShift : ∀ i j, B (e i) (f' j) = if i = j then 1 else 0 := fun i j => by
    rw [hf', map_smul, (p i j).2.2]
    split_ifs with q
    exacts [q ▸ inv_mul_cancel₀ (d0 i), smul_zero _]
  obtain ⟨dt, sg⟩ := det_ne_zero_and_period_matrix (N := (of f')ᵀ) (E := (of e)ᵀ) h one_pos (fun i j => by rw [conjTranspose_mul_transpose_apply, hB, decodeCentered]) (fun i j => by rw [conjTranspose_mul_transpose_apply, hB, (p j i).1]) fun i j => by
    rw [conjTranspose_mul_transpose_apply, hB, decodeShift]
    exact if_congr eq_comm rfl rfl
  obtain ⟨T, hT⟩ : ∃ T : V (Fin g) →ₗ[ℝ] Fin g → ℂ, ∀ a, T a = ∑ i, a.1 i • e i + ∑ i, a.2 i • f' i :=
    ⟨(Fintype.linearCombination ℝ e).coprod (Fintype.linearCombination ℝ f'), fun _ => rfl⟩
  have t : ∀ a, (of f')ᵀ *ᵥ remaining_condition ((of f')ᵀ⁻¹ * (of e)ᵀ) a = T a := fun a => by
    rw [remaining_condition, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ dt.isUnit, transpose_mulVec_eq_sum_real_smul, transpose_mulVec_eq_sum_real_smul, hT]
  refine ⟨e, f', ∏ i, d i, T, dt, sg, Finset.prod_ne_zero_iff.2 fun i _ => (m i).2.2, t, fun a o => ?_, fun a o => ?_, fun a b => ?_⟩
  · obtain ⟨u, v, q⟩ := sp _ o
    refine AddSubgroup.subset_closure ⟨(u, fun i => v i * d i), period_map_injective sg (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 dt.isUnit) ?_)⟩
    rw [t, t, q, hT]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hf', smul_smul, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg (· • f i) (by simp [localShiftPoint, d0])
  · rw [map_nsmul]
    refine (AddSubgroup.closure_le (Λ.comap ((∏ i, d i) • T).toAddMonoidHom)).2 ?_ o
    rintro _ ⟨l, rfl⟩
    show (∏ i, d i) • T (localShiftPoint l) ∈ Λ
    rw [hT, smul_add, Finset.smul_sum (f := fun i => (localShiftPoint l).2 i • f' i)]
    refine add_mem (nsmul_mem (sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℝ (l.1 i) (e i)).symm ▸ zsmul_mem (m i).1 _) _) (sum_mem fun i _ => ?_)
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [hc, smul_comm, mul_comm, mul_smul, hf', ← Nat.cast_smul_eq_nsmul ℝ (d i), smul_inv_smul₀ (d0 i)]
    exact (Int.cast_smul_eq_zsmul ℝ (l.2 i) (c • f i)).symm ▸ zsmul_mem (nsmul_mem (m i).2.1 c) _
  · have hEqOfFEq : ∀ i j, B (f' i) (e j) = -if j = i then 1 else 0 := fun i j => by rw [alt, decodeShift]
    have hIdem4 := fun i j => (p i j).1
    rw [hB, hT, hT, sym, dotProduct_comm a.1, dotProduct_comm a.2]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hIdem4, decodeCentered, decodeShift, hEqOfFEq]
    simp [dotProduct, sub_eq_neg_add]

end CanonicalHeights2.P.SymplecticRiemannFormBasis
