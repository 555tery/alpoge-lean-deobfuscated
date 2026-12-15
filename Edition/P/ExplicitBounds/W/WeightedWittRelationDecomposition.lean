/- Reading edition
Combines weighted decompositions of monomials and a bilinear form power with Witt
coordinate relations to obtain bounded membership modulo a Frobenius power.
-/

import P.ExplicitBounds.C.CurveWittCoordinateEmbeddings
import P.ExplicitBounds.H.HomogeneousBinaryFormDivision

noncomputable section
namespace ArithBounds.Curves2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weightAtMost_mono4 {ω : ι → ℝ} {x y : ℝ} {Q : CoordPolynomial K dep} (h : Q ∈ weightAtMost p dep K ω x)
    (hxy : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

private theorem C_mem_weightAtMost2 (ω : ι → ℝ) (c : K) : (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, indexWeight]
  · exact absurd rfl ha

private theorem X_pow_mem_exactWeight (v : CoordIndex dep) (e : ℕ) :
    (X v ^ e : CoordPolynomial K dep) ∈ exactWeight p dep K 1 (e * coordWeight p v) := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aeval_mem_weightAtMost {σ : Type} (f : σ → CoordPolynomial K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ weightAtMost p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ weightAtMost p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using C_mem_weightAtMost2 (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf i) _) ih

end degrees

section SpanSection
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem zero_coord_weight_le_inv_p (l : Fin 5) :
    (X (wittCoordinateIndex l 0) : CoordPolynomial K fiveVariableWittDepth) ∈ weightAtMost p fiveVariableWittDepth K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := X_pow_mem_exactWeight (p := p) (K := K) (wittCoordinateIndex l 0) 1
  refine mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [coordWeight, wittCoordinateIndex, fiveVariableWittDepth, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem cast_mul_one_div (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem frobenius_lift_X_zero :
    wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) = X (wittCoordinateIndex 0 0) ^ p := by
  simp [wittFrobeniusSubstitution, wittVariables, wittCoordinateIndex, WittVector.coeff_mk]

private theorem witt_coeffs_mem_relation_space (r : Fin 2 → WittVector p (CoordPolynomial K fiveVariableWittDepth)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ ArithmeticCore.relationSpace p K 2 k r ∧ (r q).coeff 1 ∈ ArithmeticCore.relationSpace p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : CoordIndex (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * coordWeight p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ ArithmeticCore.relationSpace p K 2 k r := by
    intro v e he
    have h := X_pow_mem_exactWeight (p := p) (K := K) v e
    rw [he] at h
    rw [ArithmeticCore.relationSpace, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun a ha => (mem_exactWeight_iff.1 h a ha).ge,
      mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [coordWeight, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [coordWeight, hp0])

private theorem exists_weighted_monomial_decomp {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hPairZeroOne : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : CoordPolynomial K fiveVariableWittDepth, X (wittCoordinateIndex 0 0) ^ i * X (wittCoordinateIndex 2 0) ^ j =
      a * aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] Δ ^ (p * T) +
        b * wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p fiveVariableWittDepth K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weightAtMost p fiveVariableWittDepth K 1 ((T *
          δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := ArithBounds.exists_homogeneous_pow_decomposition (T := p * T)
    (n := p * (n + 1) - 1) hΔ hPairZeroOne ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] : Fin 2 → CoordPolynomial K fiveVariableWittDepth) l ∈
      weightAtMost p fiveVariableWittDepth K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact zero_coord_weight_le_inv_p _
  refine ⟨aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] A,
    aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] CoordPolynomial K fiveVariableWittDepth) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, frobenius_lift_X_zero, ← pow_mul]
  · exact cast_mul_one_div (p := p) (n + 1) ▸ aeval_mem_weightAtMost _ hf hA
  · exact cast_mul_one_div (p := p) (T * δ) ▸ aeval_mem_weightAtMost _ hf hB

private theorem exists_weighted_bilinear_pow_decomp {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hPairZeroOne : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : CoordPolynomial K fiveVariableWittDepth, (X (wittCoordinateIndex 3 0) * X (wittCoordinateIndex 0 0) +
        X (wittCoordinateIndex 4 0) * X (wittCoordinateIndex 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] Δ ^ (p * T) +
        b * wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p fiveVariableWittDepth K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p fiveVariableWittDepth K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : CoordPolynomial K fiveVariableWittDepth,
      y = a * aeval ![X (wittCoordinateIndex 0 0), X (wittCoordinateIndex 2 0)] Δ ^ (p * T) +
        b * wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1) ∧
      a ∈ weightAtMost p fiveVariableWittDepth K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightAtMost p fiveVariableWittDepth K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := exists_weighted_monomial_decomp (p := p) hΔ hPairZeroOne (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : CoordPolynomial K fiveVariableWittDepth) ∈
        weightAtMost p fiveVariableWittDepth K 1 0 := by
      rw [← map_natCast (C : K →+* CoordPolynomial K fiveVariableWittDepth)]
      exact C_mem_weightAtMost2 1 _
    have hc := mul_mem_weightAtMost (mul_mem_weightAtMost hch (pow_mem_weight_le (zero_coord_weight_le_inv_p (p := p) (K := K) 3) i))
      (pow_mem_weight_le (zero_coord_weight_le_inv_p (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', cast_mul_one_div] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_weightAtMost hc ha, mul_mem_weightAtMost hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : CoordPolynomial K fiveVariableWittDepth) *
      X (wittCoordinateIndex 3 0) ^ i * X (wittCoordinateIndex 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem geometric_sum_weight_bound (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : CoordPolynomial K fiveVariableWittDepth) ^ p) ^ i *
      ((X (wittCoordinateIndex 3 0) * X (wittCoordinateIndex 0 0) +
        X (wittCoordinateIndex 4 0) * X (wittCoordinateIndex 2 0)) ^ p) ^ (L - 1 - i) ∈
      weightAtMost p fiveVariableWittDepth K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (wittCoordinateIndex 3 0) * X (wittCoordinateIndex 0 0) +
      X (wittCoordinateIndex 4 0) * X (wittCoordinateIndex 2 0) : CoordPolynomial K fiveVariableWittDepth) ∈
      weightAtMost p fiveVariableWittDepth K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_weightAtMost (zero_coord_weight_le_inv_p 3) (zero_coord_weight_le_inv_p 0))
      (mul_mem_weightAtMost (zero_coord_weight_le_inv_p 4) (zero_coord_weight_le_inv_p 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : CoordPolynomial K fiveVariableWittDepth) ^ p) ^ i ∈ weightAtMost p fiveVariableWittDepth K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact C_mem_weightAtMost2 1 _
  refine weightAtMost_mono4 (mul_mem_weightAtMost hm (pow_mem_weight_le (pow_mem_weight_le hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end SpanSection

theorem mem_frobenius_span_sup_relations {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (CoordPolynomial K fiveVariableWittDepth)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A hCastNonneg2 secondPoly2 : CoordPolynomial K fiveVariableWittDepth} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (wittCoordinateIndex 3 0) *
      MvPolynomial.X (wittCoordinateIndex 0 0) + MvPolynomial.X (wittCoordinateIndex 4 0) *
        MvPolynomial.X (wittCoordinateIndex 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (hPairZeroOne : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ weightAtMost p fiveVariableWittDepth K 1 n) (hA : A ∈ weightAtMost p fiveVariableWittDepth K 1 c)
    (hFirstMem4 : hCastNonneg2 ∈ weightAtMost p fiveVariableWittDepth K 1 c) (hSecondMem2 : secondPoly2 ∈
        weightAtMost p fiveVariableWittDepth K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (wittCoordinateIndex 0 0),
        MvPolynomial.X (wittCoordinateIndex 2 0)] Δ ^ (p * T) * P =
      A * wittFrobeniusSubstitution p fiveVariableWittDepth K (MvPolynomial.X 0) ^ (n + 1) + hCastNonneg2 * (r 0).coeff 0 ^ p +
        secondPoly2 * (r 0).coeff 1)
    (hk : 1 ≤ k) (hkBound8 : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {wittFrobeniusSubstitution p fiveVariableWittDepth K (MvPolynomial.X 0) ^ (n + 1)} ⊔
        ArithmeticCore.relationSpace p K 2
        k r) *
      weightAtMost p fiveVariableWittDepth K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := exists_weighted_bilinear_pow_decomp (p := p) (K := K) (T := T) (n := n) hΔ hPairZeroOne
  have hg := geometric_sum_weight_bound (p := p) m (T * δ + n + 1)
  set η : CoordPolynomial K fiveVariableWittDepth := X (wittCoordinateIndex 3 0) * X (wittCoordinateIndex 0 0) +
    X (wittCoordinateIndex 4 0) * X (wittCoordinateIndex 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : CoordPolynomial K fiveVariableWittDepth) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have hCMulPowEq : (C m : CoordPolynomial K fiveVariableWittDepth) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : CoordPolynomial K fiveVariableWittDepth) ^ p) (η ^ p) (T * δ + n + 1)
  have hCMulPowMulPEq : (C m : CoordPolynomial K fiveVariableWittDepth) ^ (p * (T * δ + n + 1)) * P =
      wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * hCastNonneg2) +
        (r 0).coeff 1 * (a * secondPoly2) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * hCMulPowEq + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at hkBound8
    exact_mod_cast hkBound8
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := witt_coeffs_mem_relation_space r hk 0
  have hmem : (C m : CoordPolynomial K fiveVariableWittDepth) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1)} ⊔ ArithmeticCore.relationSpace p K 2 k r) *
        weightAtMost p fiveVariableWittDepth K 1 k := by
    rw [hCMulPowMulPEq]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (weightAtMost_mono4 (mul_mem_weightAtMost ha hA) ?_) (weightAtMost_mono4 (mul_mem_weightAtMost hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (weightAtMost_mono4 (mul_mem_weightAtMost ha hFirstMem4) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (weightAtMost_mono4 (mul_mem_weightAtMost ha hSecondMem2) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (witt_coeffs_mem_relation_space r hk 1).1)
        (weightAtMost_mono4 (mul_mem_weightAtMost hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : CoordPolynomial K fiveVariableWittDepth) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end ArithBounds.Curves2
