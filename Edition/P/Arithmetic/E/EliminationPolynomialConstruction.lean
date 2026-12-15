/- Reading edition
Shows a kernel vector of the elimination matrix yields a nonzero univariate polynomial
vanishing at a coordinate of a nondegenerate root, whose coefficients are signed minors.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open MvPolynomial

private def toExponent4 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma exponent_finsupp_injective {r D : ℕ} : Function.Injective (toExponent4 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [toExponent4] using this

private def liftedPolynomial {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (toExponent4 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma lifted_coeff_coeff_eq_sum {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((liftedPolynomial u).coeff α).coeff k = ∑ c, if toExponent4 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold liftedPolynomial
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma sum_ite_unique_zero_or_term {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma index_eq_of_same_exponent {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (toExponent4 a.1 = α ∧ (a.2 : ℕ) = k) → (toExponent4 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (exponent_finsupp_injective (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma lifted_coeff_zero_or_entry {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((liftedPolynomial u).coeff α).coeff k = 0 ∨ ∃ c, ((liftedPolynomial u).coeff α).coeff k = u c := by
  rw [lifted_coeff_coeff_eq_sum]
  exact sum_ite_unique_zero_or_term _ u (index_eq_of_same_exponent α k)

private lemma lifted_ne_zero_of_ne_zero {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : liftedPolynomial u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := lifted_coeff_coeff_eq_sum u (toExponent4 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (index_eq_of_same_exponent _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def columnPoly {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma eval_lifted_eq_sum_columns {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (liftedPolynomial u) = ∑ c, C (u c) * columnPoly f j c := by
  unfold liftedPolynomial columnPoly
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [toExponent4, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma column_poly_total_degree_le {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdeg : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)) :
    (columnPoly f j c).totalDegree ≤ rowDegreeBound r n := by
  unfold columnPoly rowDegreeBound
  have hcBound3 : (c.2 : ℕ) ≤ degreeBound13 r n := Nat.lt_succ_iff.mp c.2.isLt
  have hProdBound : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (degreeBound13 r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ degreeBound13 r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (hdeg i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ degreeBound13 r n := by
    rw [totalDegree_X_pow]; exact hcBound3
  have hD : degreeBound13 r n ≤ n * degreeBound13 r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (degreeBound13 r n * n) + n * degreeBound13 r n := Nat.add_le_add hProdBound (hX.trans hD)
    _ = (r + 1) * n * degreeBound13 r n := by ring

private lemma column_poly_coeff_eq_zero_of_large {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdeg : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : rowDegreeBound r n < γ i) : (columnPoly f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (column_poly_total_degree_le f j hn hdeg c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma column_combination_eq_zero_of_kernel {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdeg : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1) → F)
    (hMAux3 : (eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).mulVec u = 0) :
    ∑ c, C (u c) * columnPoly f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (columnPoly f j c).coeff γ = 0 by rw [hs]; simp
  by_cases hProduct3 : ∀ i, γ i ≤ rowDegreeBound r n
  · let γ' : Fin r → Fin (rowDegreeBound r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (hProduct3 i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun hMAux3 γ'
    simp only [Matrix.mulVec, dotProduct, eliminationMatrix3, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at hProduct3
    obtain ⟨i, hi⟩ := hProduct3
    exact Finset.sum_eq_zero fun c _ => by rw [column_poly_coeff_eq_zero_of_large f j hn hdeg c γ i hi, mul_zero]

theorem elimination_polynomial_reduction_holds : EliminationPolynomialReduction := by
  intro hTrans hKM hL4 F _ r n f a j hn hdeg hRealization hJac
  have hcard : Fintype.card (Fin r → Fin (rowDegreeBound r n + 1)) = minorSizeBound r n := by
    simp [minorSizeBound]
  obtain ⟨m, u, hm, hu, hMAux3, hMin2⟩ := hKM _ _ F (eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)) (hTrans r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (liftedPolynomial u) = 0 := by
    rw [eval_lifted_eq_sum_columns]; exact column_combination_eq_zero_of_kernel f j hn hdeg u hMAux3
  obtain ⟨α, hα, hRoot5⟩ := hL4 (Fin r) F f (X j) a (liftedPolynomial u) (lifted_ne_zero_of_ne_zero u hu) hRealization hJac hP
  refine ⟨(liftedPolynomial u).coeff α, hα, by simpa using hRoot5, fun k => ?_⟩
  rcases lifted_coeff_zero_or_entry u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases hMin2 c with h | ⟨importedIteratedJumpAckermannBound, sigmaMatrices, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, importedIteratedJumpAckermannBound, sigmaMatrices, hcard ▸ hm, h⟩

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
