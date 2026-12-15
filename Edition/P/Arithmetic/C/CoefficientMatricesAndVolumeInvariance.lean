/- Reading edition
Develops coefficient matrices for changes of spanning families, proves orthonormality
survives integral changes with integral inverses, and shows volumes are invariant under
label symmetries and change by a constant between bases.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

namespace ArithmeticCore.ValuedFunctionFields.BasisChange2

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem sum_smul_change_basis {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem coeff_matrix_mul {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, sum_smul_change_basis hQ]
  simp [Matrix.mul_apply]

theorem one_matrix_smul_sum {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem coeff_matrix_unique {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem exists_coeff_matrix_of_mem_span {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem det_ne_zero_of_span_eq {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := exists_coeff_matrix_of_mem_span hf
  have h1 : M * M' = 1 := coeff_matrix_unique he fun i => by rw [← coeff_matrix_mul hM hM' i, one_matrix_smul_sum]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem orthonormal_of_integral_change {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : IsOrthonormal2 b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : IsOrthonormal2 b ν e := by
  intro a
  rw [sum_smul_change_basis hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section UniformGrowthWitnessExistence

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem cofinite_val_le_one (x : Ω) : AlmostEverywhereOnPlaces (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem cofiniteReduction_forall (hB : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → NormalizedPlace L t → Prop) (h : ∀ i, AlmostEverywhereOnPlaces (p i)) :
    AlmostEverywhereOnPlaces fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, AlmostEverywhereOnPlaces fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem volume_eq_of_label_symmetry {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : IsGaloisEquivariantNormFamily N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : NormalizedPlace L t} (hm : b.IsPullbackBy γ b') :
    determinantNorm Ω (ν b') e = determinantNorm Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc determinantNorm Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold determinantNorm
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = determinantNorm Ω (ν b) e := σ.iInf_comp

theorem equivariant_of_coeffs_mem {N N' : FiniteIntermediateField L t} (hle : N.1 ≤ N'.1) {ν : NormalizedPlace L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : IsGaloisEquivariantNormFamily N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hCoeffMem53 : ∀ i j, c i j ∈ N'.1) : IsGaloisEquivariantNormFamily N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, hCoeffMem53 i j⟩
  rw [sum_smul_change_basis hc, sum_smul_change_basis hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem basis_props_of_galois_orthonormal (hN : ∀ b : Valuation Ω ℝ≥0, LocalNormProperties Ω V V b) (hM : MeanValueAxioms L t)
    {ν : NormalizedPlace L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : HasGaloisOrthonormalBasis ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, IsGaloisEquivariantNormFamily N ν e) ∧ (AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (ν b) e) ∧ IsAdmissiblePlaceFunction fun b => size2 (determinantNorm Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := exists_coeff_matrix_of_mem_span (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := exists_coeff_matrix_of_mem_span (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := coeff_matrix_unique he fun i => by rw [← coeff_matrix_mul hc hd i, one_matrix_smul_sum]
  obtain ⟨N', hle, hBounds2, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have hCoeffMem53 : ∀ i j, c i j ∈ N'.1 := fun i j => hBounds2 _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : IsGaloisEquivariantNormFamily N' ν e := equivariant_of_coeffs_mem hle hr hc hCoeffMem53
  have hNear : AlmostEverywhereOnPlaces fun b => IsOrthonormal2 b.1 (ν b) e := by
    have h1 := cofiniteReduction_forall hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => cofinite_val_le_one _
    have h2 := cofiniteReduction_forall hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => cofinite_val_le_one _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, hBasicBound⟩ := hp b hb
    exact orthonormal_of_integral_change hu hc hcd (fun i j => hc1 (i, j)) fun i j => hBasicBound (i, j)
  refine ⟨⟨N', hR⟩, hNear, ⟨N', fun b b' hAgreement => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' hAgreement
    show size2 (determinantNorm Ω (ν b) e) = size2 (determinantNorm Ω (ν b') e)
    rw [volume_eq_of_label_symmetry hR γ hm]
  · obtain ⟨x, hx, hp⟩ := hNear
    refine ⟨x, hx, fun b hb => ?_⟩
    show size2 (determinantNorm Ω (ν b) e) = 0
    have h1 := (hN b.1).change2 (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (one_matrix_smul_sum e)] at h1
    rw [h1, Matrix.det_one, map_one, neg_log_one]

theorem log_volume_diff_const (hN : ∀ b : Valuation Ω ℝ≥0, LocalNormProperties Ω V V b) {ν : NormalizedPlace L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : NormalizedPlace L t, HasOrthogonalBasis b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (hSpanE3 : Submodule.span Ω (Set.range e) = W)
    (hSpanF2 : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : NormalizedPlace L t, size2 (determinantNorm Ω (ν b) e) = size2 (b.1 x) + size2 (determinantNorm Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [hSpanE3] at h1
    rw [hSpanF2] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [hSpanE3, ← hSpanF2]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := exists_coeff_matrix_of_mem_span (u := f) fun i => by rw [hSpanF2, ← hSpanE3]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, det_ne_zero_of_span_eq he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, hsu, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [hSpanF2, HasOrthogonalBasis.finrank_eq_of_span_eq hu hsu] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := exists_coeff_matrix_of_mem_span (u := u) fun i => by rw [hsu, ← hSpanF2]; exact Submodule.subset_span ⟨i, rfl⟩
  have hQNonneg : Q.det ≠ 0 := det_ne_zero_of_span_eq hf hQ fun i => by
    rw [hSpanF2, ← hsu]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).change2 (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).change2 (ν b) _ u Q hu
  rw [← funext (coeff_matrix_mul hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, neg_log_mul ((b.1.ne_zero_iff).mpr (det_ne_zero_of_span_eq he hM hfe))
    ((b.1.ne_zero_iff).mpr hQNonneg)]

end UniformGrowthWitnessExistence

end ArithmeticCore.ValuedFunctionFields.BasisChange2

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal

theorem basis_degree_step_holds : BasisDegreeStep := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have hEvalMem : ∀ b : Valuation Ω ℝ≥0, LocalNormProperties Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_eq_span_variable_pow⟩ := linearIndependent_and_span_base (Submodule.span Ω (Set.range e))
  obtain ⟨hBezout2, hPreimage5, hSizeBound30⟩ := BasisChange2.basis_props_of_galois_orthonormal hEvalMem hML hA he
  obtain ⟨-, -, hFinite5⟩ := BasisChange2.basis_props_of_galois_orthonormal hEvalMem hML (homogeneous_eq_span_variable_pow ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := BasisChange2.log_volume_diff_const hEvalMem hA.1 he hi rfl homogeneous_eq_span_variable_pow
  have hp := hML.product x hx
  have hFun : (fun b => size2 (determinantNorm Ω (ν b) e)) =
      (fun b : NormalizedPlace L t => size2 (b.1 x)) + fun b => size2 (determinantNorm Ω (ν b) (base_proof (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨hSizeBound30, ?_, hBezout2, hPreimage5⟩
  unfold avgLogCovolume
  rw [hFun, hML.linear2.add _ _ hp.1 hFinite5, hp.2, zero_add]

end ArithmeticCore.ValuedFunctionFields
