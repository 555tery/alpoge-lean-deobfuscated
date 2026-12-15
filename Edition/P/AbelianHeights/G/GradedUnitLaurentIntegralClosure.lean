/- Reading edition
Shows a ℤ-graded domain whose nonzero homogeneous elements are units and which has a
nonzero degree-one element is a Laurent polynomial ring over a degree-zero field, hence
integrally closed.
-/

module

public import P.AbelianHeights.G.GradedAlgebraIntegralityStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open DirectSum Polynomial

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

private lemma inv_mem_neg_grade {w : Aˣ} {i : ℤ} (hw : (w : A) ∈ 𝒜 i) :
    ((w⁻¹ : Aˣ) : A) ∈ 𝒜 (-i) := by
  have h := coe_decompose_mul_add_of_left_mem 𝒜 (b := ((w⁻¹ : Aˣ) : A)) (j := -i) hw
  rw [Units.mul_inv, add_neg_cancel, decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at h
  have h' := congrArg (((w⁻¹ : Aˣ) : A) * ·) h
  simp only [mul_one, Units.inv_mul_cancel_left] at h'
  exact h' ▸ SetLike.coe_mem _

private lemma zpow_mem_grade {U : Aˣ} (hU : (U : A) ∈ 𝒜 1) (m : ℤ) :
    ((U ^ m : Aˣ) : A) ∈ 𝒜 m := by
  have hn (n : ℕ) : ((U ^ n : Aˣ) : A) ∈ 𝒜 n := by
    simpa using SetLike.pow_mem_graded n hU
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using hn n
  · simpa using inv_mem_neg_grade (hn n)

private lemma gradeZero_isField [Nontrivial A] (hu : ∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) :
    IsField (SetLike.GradeZero.subalgebra 𝒜) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨w, hw⟩ := hu 0 a a.2 fun h ↦ ha (Subtype.ext h)
    have hw0 : (w : A) ∈ 𝒜 0 := hw ▸ a.2
    have hinv : ((w⁻¹ : Aˣ) : A) ∈ 𝒜 0 := by simpa using inv_mem_neg_grade hw0
    refine ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    simp [← hw]

private lemma mul_pow_eq_gradeZero_mul_pow {U : Aˣ} (hU : (U : A) ∈ 𝒜 1) {i : ℤ} {a : A}
    (ha : a ∈ 𝒜 i) : ∃ c ∈ 𝒜 0, ∃ m : ℕ, a * (U : A) ^ i.natAbs = c * (U : A) ^ m := by
  refine ⟨a * ((U ^ (-i) : Aˣ) : A), ?_, (i + i.natAbs).toNat, ?_⟩
  · simpa using SetLike.mul_mem_graded ha (zpow_mem_grade hU (-i))
  have hm : ((i + i.natAbs).toNat : ℤ) = i + i.natAbs := Int.toNat_of_nonneg (by omega)
  rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast U (i + i.natAbs).toNat, hm, ← zpow_add, neg_add_cancel_left, zpow_natCast]

private lemma exists_mul_pow_eq_aeval {U : Aˣ} (hU : (U : A) ∈ 𝒜 1) (a : A) :
    ∃ n : ℕ, ∃ f : (SetLike.GradeZero.subalgebra 𝒜)[X], a * (U : A) ^ n = aeval (U : A) f := by
  refine Decomposition.inductionOn 𝒜 ⟨0, 0, by simp⟩ (fun {i} a ↦ ?_)
    (fun a b ⟨n, f, hf⟩ ⟨m, g, hg⟩ ↦ ⟨n + m, f * X ^ m + g * X ^ n, ?_⟩) a
  · obtain ⟨c, hc, m, h⟩ := mul_pow_eq_gradeZero_mul_pow hU a.2
    exact ⟨_, C ⟨c, hc⟩ * X ^ m, by simpa using h⟩
  · simp only [map_add, map_mul, map_pow, aeval_X, ← hf, ← hg]
    ring

private lemma aeval_injective_of_degree_one_ne_zero [IsDomain A] {u : A} (hu1 : u ∈ 𝒜 1) (hu0 : u ≠ 0) :
    Function.Injective (aeval (R := SetLike.GradeZero.subalgebra 𝒜) u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hmem (j : ℕ) : (f.coeff j : A) * u ^ j ∈ 𝒜 j := by
    simpa using SetLike.mul_mem_graded (f.coeff j).2 (SetLike.pow_mem_graded j hu1)
  ext j
  have key : GradedRing.proj 𝒜 j (aeval u f) = f.coeff j * u ^ j := by
    rw [aeval_eq_sum_range, map_sum, Finset.sum_eq_single j]
    · rw [Subalgebra.smul_def, smul_eq_mul, GradedRing.proj_apply, decompose_of_mem_same 𝒜 (hmem j)]
    · intro e _ hMem
      rw [Subalgebra.smul_def, smul_eq_mul, GradedRing.proj_apply,
        decompose_of_mem_ne 𝒜 (hmem e) (Int.natCast_inj.not.mpr hMem)]
    · intro hj
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj)]
      simp
  rw [hf, map_zero, eq_comm, mul_eq_zero] at key
  simpa using key.resolve_right (pow_ne_zero _ hu0)

theorem integrallyClosed_of_graded_units : gradedUnitsIntegrallyClosedStatement := by
  intro k A _ _ _ _ 𝒜 _ hu ⟨u, hu1, hu0⟩
  let := (gradeZero_isField hu).toField
  obtain ⟨U, rfl⟩ := hu 1 u hu1 hu0
  let : Algebra (SetLike.GradeZero.subalgebra 𝒜)[X] A := (aeval (U : A)).toAlgebra
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors
    (X_ne_zero (R := SetLike.GradeZero.subalgebra 𝒜))
  have : IsLocalization (Submonoid.powers (X : (SetLike.GradeZero.subalgebra 𝒜)[X])) A := by
    rw [isLocalization_iff]
    refine ⟨?_, fun a ↦ ?_, fun {f g} h ↦ ⟨1, ?_⟩⟩
    · rintro ⟨_, n, rfl⟩
      simpa [RingHom.algebraMap_toAlgebra] using U.isUnit.pow n
    · obtain ⟨n, f, hf⟩ := exists_mul_pow_eq_aeval hu1 a
      exact ⟨⟨f, X ^ n, n, rfl⟩, by simpa [RingHom.algebraMap_toAlgebra] using hf⟩
    · simpa using aeval_injective_of_degree_one_ne_zero hu1 hu0 h
  exact isIntegrallyClosed_of_isLocalization A _ hM

end ArithmeticCore.AbelianHeights2.Growth4
