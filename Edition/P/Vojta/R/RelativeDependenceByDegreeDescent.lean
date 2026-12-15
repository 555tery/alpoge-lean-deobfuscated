/- Reading edition
Derives a bounded relative polynomial relation with a nonvanishing partial derivative by
specializing independent parameters and descending in total degree.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace RelativeSimpleRelationBound

open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5)

theorem bounded_mono88 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono88 h hb, he⟩

theorem total_degree_pderiv_lt_of_ne_zero3 {R σ : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, hIndexWeightEq⟩ := Finset.exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  have : (pderiv i p).totalDegree = m.sum fun _ e => e := hIndexWeightEq
  omega

theorem eq_constant_of_pderiv_eq_zero2 {K ι : Type} [Field K] [CharZero K] (F : MvPolynomial ι K)
    (h : ∀ i, pderiv i F = 0) : F = C (F.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun j => (hcon j).symm)
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      exact absurd h2 (Nat.cast_add_one_ne_zero _)

variable {K ι β : Type} [Field K] [CharZero K] (b : β → K) (z : ι → K)

omit [CharZero K] in
theorem aeval_aeval_sum_elim_X_C2 (H : MvPolynomial (ι ⊕ β) ℤ) :
    aeval z (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = aeval (Sum.elim z b) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v h =>
    rw [map_mul, map_mul, map_mul, h, aeval_X, aeval_X]
    cases v <;> simp

theorem specialize_right_injective (hb : AlgebraicIndependent ℚ b) :
    Function.Injective (aeval (Sum.elim X (C ∘ b)) : MvPolynomial (ι ⊕ β) ℤ →ₐ[ℤ] MvPolynomial ι K) := by
  have hbAux11 : Function.Injective (aeval b : MvPolynomial β ℤ →ₐ[ℤ] K) :=
    hb.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have heq : ∀ H : MvPolynomial (ι ⊕ β) ℤ,
      aeval (Sum.elim X (C ∘ b)) H = map (aeval b).toRingHom (sumRingEquiv ℤ ι β H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v h => cases v <;> simp [h, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  intro H H' hH
  rw [heq, heq] at hH
  exact (sumRingEquiv ℤ ι β).injective (map_injective _ hbAux11 hH)

theorem pderiv_nonzero_or_smaller_relation (H : MvPolynomial (ι ⊕ β) ℤ) (hψ : (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0)
    (hw : aeval (Sum.elim z b) H = 0) : (∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0) ∨
      ∃ i, (aeval (Sum.elim X (C ∘ b)) (pderiv (Sum.inl i) H) : MvPolynomial ι K) ≠ 0 ∧
        aeval (Sum.elim z b) (pderiv (Sum.inl i) H) = 0 := by
  by_cases hex : ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0
  · exact Or.inl hex
  push Not at hex
  right
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have hz : ∀ i, pderiv i (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = 0 := fun i => by
    rw [← aeval_sumElim_pderiv_inl]
    by_contra hNonzero
    exact imported_bound_spec i hNonzero (hex i)
  have hC := eq_constant_of_pderiv_eq_zero2 _ hz
  have hcomp := aeval_aeval_sum_elim_X_C2 b z H
  rw [hw, hC, aeval_C] at hcomp
  apply hψ
  rw [hC]
  simpa using hcomp

theorem exists_bounded_relation_with_nonzero_pderiv (n : ℕ) : ∀ H : MvPolynomial (ι ⊕ β) ℤ, H.totalDegree ≤ n →
    (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0 → aeval (Sum.elim z b) H = 0 →
      ∃ Q : MvPolynomial (ι ⊕ β) ℤ, Q.totalDegree ≤ n ∧ coeffNatAbsSum5 Q ≤ n ^ n * coeffNatAbsSum5 H ∧
        aeval (Sum.elim z b) Q = 0 ∧ ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) Q) ≠ 0 := by
  induction n with
  | zero =>
    intro H hIndexWeightEq hψ hw
    rcases pderiv_nonzero_or_smaller_relation b z H hψ hw with hex | ⟨i, hψ', -⟩
    · exact ⟨H, hIndexWeightEq, by simp, hw, hex⟩
    · exfalso
      have hNonzero : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have := total_degree_pderiv_lt_of_ne_zero3 H _ hNonzero
      omega
  | succ n ih =>
    intro H hIndexWeightEq hψ hw
    rcases pderiv_nonzero_or_smaller_relation b z H hψ hw with hex | ⟨i, hψ', hw'⟩
    · exact ⟨H, hIndexWeightEq, le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos n)), hw, hex⟩
    · have hNonzero : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have hlt := total_degree_pderiv_lt_of_ne_zero3 H _ hNonzero
      obtain ⟨Q, hQAux, hQAux6, hPowNonnegQ, hQi⟩ := ih _ (by omega) hψ' hw'
      refine ⟨Q, hQAux.trans (Nat.le_succ n), ?_, hPowNonnegQ, hQi⟩
      calc coeffNatAbsSum5 Q ≤ n ^ n * coeffNatAbsSum5 (pderiv (Sum.inl i) H) := hQAux6
        _ ≤ n ^ n * ((n + 1) * coeffNatAbsSum5 H) := Nat.mul_le_mul_left _
            ((ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_pderiv_le4 H _).trans (Nat.mul_le_mul_right _ hIndexWeightEq))
        _ ≤ (n + 1) ^ (n + 1) * coeffNatAbsSum5 H := by
            rw [← mul_assoc, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem coeff_abs_sum_rename_of_injective2 {σ τ : Type} {φ : σ → τ} (hφ : Function.Injective φ) (Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename φ Q).support, ((rename φ Q).coeff a).natAbs = coeffNatAbsSum5 Q := by
  classical
  rw [support_rename_of_injective hφ, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hφ h]
  simp only [coeff_rename_mapDomain φ hφ]
  rfl

theorem independent_over_gen_of_algebraic {K ι γ : Type} [Field K] [CharZero K] (c : γ → K) (z : ι → K) (B : Set K)
    (hc : ∀ j, IsAlgebraic (Algebra.adjoin ℚ B) (c j)) (hz : AlgebraicIndependent (Algebra.adjoin ℚ B) z) :
    AlgebraicIndependent (gen c) z := by
  rw [gen, IntermediateField.algebraicIndependent_adjoin_iff]
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K) z :=
    hz.subalgebraAlgebraicClosure
  have hle : Algebra.adjoin ℚ (Set.range c) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K).restrictScalars ℚ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hc j
  rw [algebraicIndependent_iff] at hS ⊢
  intro p hp
  let φ : Algebra.adjoin ℚ (Set.range c) →+* Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K :=
    (Subalgebra.inclusion hle).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective hle
  have h0 := hS (map φ p) (by rw [aeval_def, eval₂_map]; exact hp)
  exact map_injective φ hφ (by rw [h0, map_zero])

theorem growth_double_and_coeff_bounds_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨hmono, hLinearGrowth⟩, hlift⟩ := hL
  have hsq : ∀ x, (x + 2) ^ 2 ≤ G x := fun x =>
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x + 2)).trans (hLinearGrowth x)
  have auxiliaryBlockCompatibility : ∀ x, x ≤ G x := fun x => le_trans (by nlinarith) (hsq x)
  have h3 : G^[3] g ≤ G' g := by
    refine le_trans ?_ (hlift g)
    rw [show 99 = 3 + 96 from rfl, Function.iterate_add_apply]
    exact (hmono.iterate 3) (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 96 g)
  have he : G (G (2 * g)) ≤ G^[3] g := hmono (hmono (le_trans (by nlinarith) (hsq g)))
  have hee : G (2 * g) * G (2 * g) + G (2 * g) ≤ G (G (2 * g)) := le_trans (by nlinarith) (hsq _)
  refine ⟨(auxiliaryBlockCompatibility _).trans (he.trans h3), ?_⟩
  calc G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ (2 ^ G (2 * g)) ^ G (2 * g) * 2 ^ G (2 * g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (G (2 * g) * G (2 * g) + G (2 * g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos (hee.trans (he.trans h3))

end RelativeSimpleRelationBound

open RelativeSimpleRelationBound in
theorem relative_dependence_bound_of_lift : RelativeRelationOfDependence := by
  intro G G' hL hD E g γ ι _ _ c z hc hz hOneLe
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range c)
  obtain ⟨hBIndependent, hSubBase, hBasisMaximal⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have : Finite B := ((Set.finite_range c).subset hSubBase).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  choose f hf using fun a : B => hSubBase a.2
  have hfinj : Function.Injective f := fun a a' h => Subtype.ext (by rw [← hf a, ← hf a', h])
  have hb : AlgebraicIndependent ℚ (Subtype.val : B → E.K) := hBIndependent
  have hSumDependent : ¬ AlgebraicIndependent ℚ (Sum.elim z (Subtype.val : B → E.K)) := by
    intro hw
    rw [AlgebraicIndependent.sumElim_iff, Subtype.range_coe] at hw
    exact hOneLe (independent_over_gen_of_algebraic c z B (fun j => hBasisMaximal _ ⟨j, rfl⟩) hw.2)
  have hFrameCond : E.StructuralData (2 * g) (Sum.elim z (Subtype.val : B → E.K)) := by
    refine ⟨by have := hz.1; omega, ?_, fun l => ?_⟩
    · rw [Fintype.card_sum]
      have := Fintype.card_le_of_injective (α := {x // x ∈ B}) f hfinj
      have := hz.2.1
      have := hc.2.1
      omega
    · rcases l with i | a
      · exact alg_of_size_mono2 (by omega) (hz.2.2 i)
      · show AlgOfSize2 _ _ (a : E.K)
        rw [← hf a]
        exact alg_of_size_mono2 (by omega) (hc.2.2 (f a))
  obtain ⟨H, hHNonneg, hErrorBound, hEigen⟩ := hD E (2 * g) (ι ⊕ B) _ hFrameCond hSumDependent
  have hψ : (aeval (Sum.elim X (C ∘ (Subtype.val : B → E.K))) H : MvPolynomial ι E.K) ≠ 0 := fun h0 =>
    hHNonneg (specialize_right_injective _ hb (h0.trans (map_zero _).symm))
  obtain ⟨Q, hQAux, hQAux6, hPowNonnegQ, i, hQi⟩ := exists_bounded_relation_with_nonzero_pderiv _ z _ H hErrorBound.1 hψ hEigen
  set φ : ι ⊕ B → γ ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ f) with hPhiEq4
  have hφ : Function.Injective φ :=
    Sum.inr_injective.sumElim (Sum.inl_injective.comp hfinj) fun _ _ => Sum.inr_ne_inl
  have hcomp : Sum.elim c z ∘ φ = Sum.elim z (Subtype.val : B → E.K) := by
    funext v
    cases v <;> simp [φ, hf]
  obtain ⟨hIndexWeightEq, hnorm⟩ := growth_double_and_coeff_bounds_of_lift hL g
  refine ⟨rename φ Q, ⟨(totalDegree_rename_le φ Q).trans (hQAux.trans hIndexWeightEq), ?_⟩, ?_, i, ?_⟩
  · rw [coeff_abs_sum_rename_of_injective2 hφ]
    exact hQAux6.trans ((Nat.mul_le_mul_left _ hErrorBound.2).trans hnorm)
  · rw [aeval_rename, hcomp]
    exact hPowNonnegQ
  · rw [show (Sum.inr i : γ ⊕ ι) = φ (Sum.inl i) from rfl, pderiv_rename hφ, aeval_rename, hcomp]
    exact hQi

end ArithmeticCore.V.Vojta.Size2
