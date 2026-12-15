/- Reading edition
Proves weight memberships for Witt coordinate monomials and Frobenius lifts, splits powers
of linear forms via a homogeneous division hypothesis, and assembles these into a stated
relation-space membership result.
-/

import P.Arithmetic.W.WittCoordinateRelationStatements

noncomputable section
namespace ArithmeticCore.D
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_weight_at_most_of_le9 {ω : ι → ℝ} {x y : ℝ} {Q : CoordPolynomial K dep} (h : Q ∈ weightAtMost p dep K ω x) (hxy : x ≤ y) :
    Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

theorem const_mem_weight_at_most_zero (ω : ι → ℝ) (c : K) : (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [AuxiliaryTheory.CoordinateModels.WittPolynomials.indexWeight]
  · exact absurd rfl ha

theorem X_pow_mem_exact_weight (v : CoordIndex dep) (e : ℕ) : (X v ^ e : CoordPolynomial K dep) ∈
    exactWeight p dep K 1 (e * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p v) := by
  classical
  refine mem_exactWeight_iff.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem var_mem_weight_at_most_coord_weight (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈
    weightAtMost p dep K 1 (AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p v) := by
  have h := X_pow_mem_exact_weight (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).le

theorem prod_pow_mem_weight_at_most {σ : Type} (f : σ → CoordPolynomial K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weightAtMost p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ weightAtMost p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact const_mem_weight_at_most_zero 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf i) _) ih

theorem aeval_mem_weight_at_most_of_homogeneous {σ : Type} (f : σ → CoordPolynomial K dep) {γ : ℝ} (hf : ∀ i,
    f i ∈ weightAtMost p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ weightAtMost p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact prod_pow_mem_weight_at_most f hf s.support s

end degrees


section transfer_prime_family_laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem cast_mul_one_div_prime (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem x_coord_zero_mem_weight_inv_prime (l : Fin 5) : (X (boundedPolyCount_bound l 0) : CoordPolynomial K depthTwo) ∈
    weightAtMost p depthTwo K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := var_mem_weight_at_most_coord_weight (p := p) (K := K) (boundedPolyCount_bound l 0)
  have hValInv : AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p (boundedPolyCount_bound l 0) = 1 / p := by
    simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight, boundedPolyCount_bound, depthTwo,
        Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [hValInv] at h

omit [Fact p.Prime] in
theorem frobenius_lift_x_zero : wittFrobeniusSubstitution p depthTwo K (X 0) = X (boundedPolyCount_bound 0 0) ^ p := by
  rw [wittFrobeniusSubstitution, aeval_X]
  simp [wittVariables, boundedPolyCount_bound, WittVector.coeff_mk]

theorem coeff_pow_mem_relation_space (r : Fin 2 → WittVector p (CoordPolynomial K depthTwo)) {k : ℕ} (hk : 1 ≤ k)
    (v : CoordIndex (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ relationSpace p K 2 k r := by
  have h := X_pow_mem_exact_weight (p := p) (K := K) v e
  rw [he] at h
  rw [relationSpace, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun a ha => (mem_exactWeight_iff.1 h a ha).ge,
    mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeff_zero_pow_and_coeff_one_mem (r : Fin 2 → WittVector p (CoordPolynomial K depthTwo)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ relationSpace p K 2 k r ∧ (r q).coeff 1 ∈ relationSpace p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_pow_mem_relation_space r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_pow_mem_relation_space r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem monomial_split_by_disc_and_frobenius (hS : HomogeneousDivisionStatement) {Δ : MvPolynomial (Fin 2) K}
    {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : CoordPolynomial K depthTwo, X (boundedPolyCount_bound 0 0) ^ i * X (boundedPolyCount_bound 2 0) ^ j =
      a * aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] Δ ^ (p * T) + b *
          wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weightAtMost p depthTwo K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ hPairZeroOne hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] : Fin 2 →
      CoordPolynomial K depthTwo) l ∈ weightAtMost p depthTwo K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using x_coord_zero_mem_weight_inv_prime (p := p) (K := K) 0
    · simpa using x_coord_zero_mem_weight_inv_prime (p := p) (K := K) 2
  refine ⟨aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] A,
      aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] CoordPolynomial K depthTwo) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, frobenius_lift_x_zero, ← pow_mul]
  · have := aeval_mem_weight_at_most_of_homogeneous _ hf hA
    rwa [cast_mul_one_div_prime] at this
  · have := aeval_mem_weight_at_most_of_homogeneous _ hf hB
    rwa [cast_mul_one_div_prime] at this


theorem linear_form_power_split (hS : HomogeneousDivisionStatement) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : CoordPolynomial K depthTwo, (X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) +
        X (boundedPolyCount_bound 4 0) * X (boundedPolyCount_bound 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] Δ ^ (p * T) + b *
          wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : CoordPolynomial K depthTwo,
      y = a * aeval ![X (boundedPolyCount_bound 0 0), X (boundedPolyCount_bound 2 0)] Δ ^ (p * T) + b *
          wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := monomial_split_by_disc_and_frobenius (p := p) hS hΔ hPairZeroOne (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : CoordPolynomial K depthTwo) ∈ weightAtMost p depthTwo K 1 0 := by
      rw [← map_natCast (C : K →+* CoordPolynomial K depthTwo)]
      exact const_mem_weight_at_most_zero 1 _
    have hc := mul_mem_weightAtMost (mul_mem_weightAtMost hch (pow_mem_weight_le (x_coord_zero_mem_weight_inv_prime (p :=
        p) (K := K) 3) i))
      (pow_mem_weight_le (x_coord_zero_mem_weight_inv_prime (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', cast_mul_one_div_prime] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_weightAtMost hc ha, mul_mem_weightAtMost hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : CoordPolynomial K depthTwo) * X (boundedPolyCount_bound 3 0) ^ i *
      X (boundedPolyCount_bound 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem geometric_sum_mem_weight_le (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : CoordPolynomial K depthTwo) ^ p) ^ i *
      ((X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
          X (boundedPolyCount_bound 2 0)) ^ p) ^ (L - 1 - i) ∈
      weightAtMost p depthTwo K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
      X (boundedPolyCount_bound 2 0) : CoordPolynomial K depthTwo) ∈
      weightAtMost p depthTwo K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_weightAtMost (x_coord_zero_mem_weight_inv_prime 3) (x_coord_zero_mem_weight_inv_prime 0))
      (mul_mem_weightAtMost (x_coord_zero_mem_weight_inv_prime 4) (x_coord_zero_mem_weight_inv_prime 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : CoordPolynomial K depthTwo) ^ p) ^ i ∈ weightAtMost p depthTwo K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact const_mem_weight_at_most_zero 1 _
  have h := mul_mem_weightAtMost hm (pow_mem_weight_le (pow_mem_weight_le hη p) (L - 1 - i))
  rw [h2] at h
  refine mem_weight_at_most_of_le9 h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem mul_eq_combination_identity {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end transfer_prime_family_laws

theorem relation_membership_statement_holds : boundedRelationSpaceMembership := by
  intro p hp K hK hIndexLeZ r m Δ P A standardEnv termModelEnv δ T n c k hS hm hr1 hΔ hPairZeroOne hP hA hENonneg hEBound hrel hOneLeK hk
  have hL := linear_form_power_split (p := p) (K := K) hS hΔ hPairZeroOne (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := geometric_sum_mem_weight_le (p := p) m (T * δ + n + 1)
  have h1 : (C m : CoordPolynomial K depthTwo) ^ p - (X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) +
      X (boundedPolyCount_bound 4 0) * X (boundedPolyCount_bound 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : CoordPolynomial K depthTwo) ^ p)
    ((X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
        X (boundedPolyCount_bound 2 0)) ^ p) (T * δ + n + 1)
  have hPowEq : (C m : CoordPolynomial K depthTwo) ^ (p * (T * δ + n + 1)) =
      (X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
          X (boundedPolyCount_bound 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : CoordPolynomial K depthTwo) ^ p) ^ i *
        ((X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
            X (boundedPolyCount_bound 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : CoordPolynomial K depthTwo) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m :
        CoordPolynomial K depthTwo) ^ p) ^ i *
      ((X (boundedPolyCount_bound 3 0) * X (boundedPolyCount_bound 0 0) + X (boundedPolyCount_bound 4 0) *
          X (boundedPolyCount_bound 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have hRelBound := mul_eq_combination_identity hPowEq hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have hCastSucc : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_zero_pow_and_coeff_one_mem r hOneLeK 0
  have he := (coeff_zero_pow_and_coeff_one_mem r hOneLeK 1).1
  have hmem : (C m : CoordPolynomial K depthTwo) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 k r) *
          weightAtMost p depthTwo K 1 k := by
    rw [hRelBound]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (mem_weight_at_most_of_le9 (mul_mem_weightAtMost ha hA) ?_) (mem_weight_at_most_of_le9
          (mul_mem_weightAtMost hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (mem_weight_at_most_of_le9
        (mul_mem_weightAtMost ha hENonneg) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (mem_weight_at_most_of_le9
        (mul_mem_weightAtMost ha hEBound) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (mem_weight_at_most_of_le9 (mul_mem_weightAtMost hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : CoordPolynomial K depthTwo) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end ArithmeticCore.D
