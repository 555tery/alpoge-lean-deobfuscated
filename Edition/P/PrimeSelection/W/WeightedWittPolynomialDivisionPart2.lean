/- Reading edition
For a polynomial nonzero at an integer Witt point, constructs a bounded weight quotient
whose remainder has translated weight strictly above the cutoff.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open MvPolynomial

namespace ArithmeticCore.PrimeBounds

open AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem coord_weight_ge_inv_pow {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : CoordIndex dep) :
    1 / (p : ℝ) ^ n ≤ coordWeight p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [coordWeight]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem index_weight_ge_inv_pow_of_ne_zero {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : WittMultiIndex dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ indexWeight p 1 a := by
  obtain ⟨v, hAv⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : indexWeight p 1 a = ∑ u ∈ a.support, (a u : ℝ) * coordWeight p u := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hAv)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ coordWeight p v := coord_weight_ge_inv_pow hn v
    _ ≤ (a v : ℝ) * coordWeight p v := le_mul_of_one_le_left (coord_weight_pos v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * coordWeight p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * coordWeight p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos u).le) (Finsupp.mem_support_iff.2 hAv)

variable {K : Type} [Field K]

private theorem translate_mem_weight_at_most [Finite ι] (y : CoordinateFamily p ι K) {Q : CoordPolynomial K dep} {γ : ℝ}
    (h : Q ∈ weightAtMost p dep K 1 γ) : translateWitt dep K y Q ∈ weightAtMost p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine mem_weightAtMost_iff.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ weightBelow p dep K 1 (γ + ε) :=
    mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact mem_weight_lt_iff.1 (translate_mem_weight_lt (fun _ => zero_le_one) y hQ) a ha

private theorem translate_neg_cancel (y : CoordinateFamily p ι K) (Q : CoordPolynomial K dep) :
    translateWitt dep K y (translateWitt dep K (-y) Q) = Q := by
  rw [← translate_witt_add, add_neg_cancel, translate_witt_zero, AlgHom.id_apply]

private theorem mem_weight_above_of_at_least {Q : CoordPolynomial K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ weightAtLeast p dep K 1 γ) : Q ∈ weightAbove p dep K 1 θ :=
  mem_weight_gt_iff.2 fun a ha => hθ.trans_le (mem_weightedDegGeOne.1 h a ha)

private theorem mem_weight_bound_one_zero (Q : CoordPolynomial K dep) : Q ∈ weightAtLeast p dep K 1 0 :=
  mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg (fun _ => zero_le_one) a

theorem localDivision : unitDivisionExists := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have hWeightUniv : indicatorWeight2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight2]
  rw [hWeightUniv]
  generalize integerWittPoint p (PrimeFieldClosure2 p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = translateWitt dep (PrimeFieldClosure2 p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = translateWitt dep (PrimeFieldClosure2 p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (PrimeFieldClosure2 p) dep y F := by
    rw [hF', constantCoeff_eq, coeff_translate_witt, D_zero, Module.End.one_apply]
  generalize ev (PrimeFieldClosure2 p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : CoordPolynomial (PrimeFieldClosure2 p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, hDelta⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := hDelta ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have hUMem : u ∈ weightAtLeast p dep (PrimeFieldClosure2 p) 1 δ := mem_weightedDegGeOne.2 fun a ha =>
      hDelta ▸ index_weight_ge_inv_pow_of_ne_zero hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨quotPoly, hQuotEq⟩ : ∃ quotPoly : CoordPolynomial (PrimeFieldClosure2 p) dep, quotPoly =
      C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : CoordPolynomial (PrimeFieldClosure2 p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have hFEq : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * quotPoly = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * hFEq +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * hQuotEq
  obtain ⟨H', hHDef⟩ : ∃ H' : CoordPolynomial (PrimeFieldClosure2 p) dep,
      H' = ∑ a ∈ quotPoly.support.filter (fun a => indexWeight p 1 a ≤ x), monomial a (quotPoly.coeff a) := ⟨_, rfl⟩
  obtain ⟨combinedPoly, hCombinedDef⟩ : ∃ combinedPoly : CoordPolynomial (PrimeFieldClosure2 p) dep,
      combinedPoly = ∑ a ∈ quotPoly.support.filter (fun a => ¬indexWeight p 1 a ≤ x), monomial a (quotPoly.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : quotPoly = H' + combinedPoly := by
    rw [hHDef, hCombinedDef, Finset.sum_filter_add_sum_filter_not]
    exact quotPoly.as_sum
  have hHMem : H' ∈ weightAtMost p dep (PrimeFieldClosure2 p) 1 x := hHDef ▸ Submodule.sum_mem _ fun a ha =>
    mem_weightAtMost_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have hCombMem : combinedPoly ∈ weightAbove p dep (PrimeFieldClosure2 p) 1 x := hCombinedDef ▸ Submodule.sum_mem _ fun a ha =>
    mem_weight_gt_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + combinedPoly * F' := by
    linear_combination (-1 : CoordPolynomial (PrimeFieldClosure2 p) dep) * key + F' * hsplit
  refine ⟨translateWitt dep (PrimeFieldClosure2 p) (-y) H', translate_mem_weight_at_most (-y) hHMem, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, translate_neg_cancel, ← hF', ← hG', e]
  refine Submodule.add_mem _ (mem_weight_above_of_at_least (hxk.trans_eq (add_zero _).symm)
    (mul_mem_weight_ge (pow_mem_weight_ge hUMem k) (mem_weight_bound_one_zero G'))) ?_
  simpa using mul_mem_weight_gt_of_gt_ge hCombMem (mem_weight_bound_one_zero F')

end ArithmeticCore.PrimeBounds
