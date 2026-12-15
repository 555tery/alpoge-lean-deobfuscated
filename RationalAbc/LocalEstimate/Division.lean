import RationalAbc.LocalEstimate.TranslationWeights

/-!
# Local division with a weight cutoff

If F is nonzero at the chosen point, divide G by F up to terms of weight
strictly above x at that point. The quotient has weight at most x even
after undoing the translation. The cutoff x can be any real number.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M57609 · lines 91–93
def LocalDivision : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : WittCoordinatePolynomial (PrimeFieldClosure p) dep) (x : ℝ),
  evalWitt (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) z) F ≠ 0 →
  ∃ H ∈ weightAtMost p dep (PrimeFieldClosure p) 1 x,
    G - F * H ∈ translatedWeightAbove dep (PrimeFieldClosure p)
      (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight Finset.univ) x

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M48219 · lines 12–54
private theorem lower_bound_coordWeight {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : WittCoordIdx dep) :
    1 / (p : ℝ) ^ n ≤ coordWeight p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [coordWeight]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem lower_bound_indexWeight {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : WittMultiIndex dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ indexWeight p 1 a := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : indexWeight p 1 a = ∑ u ∈ a.support, (a u : ℝ) * coordWeight p u := by
    simp [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hv)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ coordWeight p v := lower_bound_coordWeight hn v
    _ ≤ (a v : ℝ) * coordWeight p v := le_mul_of_one_le_left (coordWeight_pos v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * coordWeight p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * coordWeight p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (coordWeight_pos u).le) (Finsupp.mem_support_iff.2 hv)

variable {K : Type} [Field K]

private theorem translate_mem_weightAtMost [Finite ι] (y : WittFamily p ι K) {Q : WittCoordinatePolynomial K dep} {γ : ℝ}
    (h : Q ∈ weightAtMost p dep K 1 γ) : translateWitt dep K y Q ∈ weightAtMost p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine mem_weightAtMost_iff.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ weightBelow p dep K 1 (γ + ε) :=
    mem_weightBelow_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact mem_weightBelow_iff.1 (translate_mem_weightBelow (fun _ => zero_le_one) y hQ) a ha

private theorem translate_neg_cancel (y : WittFamily p ι K) (Q : WittCoordinatePolynomial K dep) :
    translateWitt dep K y (translateWitt dep K (-y) Q) = Q := by
  rw [← translate_add, add_neg_cancel, translate_zero, AlgHom.id_apply]

-- Keep the prime instance in the type for comparison with project 11.
private theorem weightAbove_of_weightAtLeast {p : ℕ} [Fact p.Prime] {ι : Type}
    {dep : ι → ℕ} {K : Type} [Field K] {Q : WittCoordinatePolynomial K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ weightAtLeast p dep K 1 γ) : Q ∈ weightAbove p dep K 1 θ :=
  mem_weightAbove_iff.2 fun a ha => hθ.trans_le (mem_weightAtLeast_iff.1 h a ha)

private theorem weightAtLeast_zero (Q : WittCoordinatePolynomial K dep) : Q ∈ weightAtLeast p dep K 1 0 :=
  mem_weightAtLeast_iff.2 fun a _ => indexWeight_nonneg (fun _ => zero_le_one) a

-- Project 11 · P.M48219 · lines 56–111
theorem local_division : LocalDivision := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have hOne : indicatorWeight (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight]
  rw [hOne]
  -- Move the point to the origin and normalize the constant coefficient.
  generalize integerWittPoint p (PrimeFieldClosure p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = translateWitt dep (PrimeFieldClosure p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = translateWitt dep (PrimeFieldClosure p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = evalWitt (PrimeFieldClosure p) dep y F := by
    rw [hF', constantCoeff_eq, coeff_translate, derivative_zero, Module.End.one_apply]
  generalize evalWitt (PrimeFieldClosure p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : WittCoordinatePolynomial (PrimeFieldClosure p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  -- Every nonconstant monomial has weight at least δ.
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have huWeight : u ∈ weightAtLeast p dep (PrimeFieldClosure p) 1 δ := by
    refine mem_weightAtLeast_iff.2 fun a ha => hδdef ▸ lower_bound_indexWeight hn ?_
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0])
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  -- A finite geometric sum gives an inverse up to a multiple of u ^ k.
  obtain ⟨quotient, hquotient⟩ : ∃ quotient : WittCoordinatePolynomial (PrimeFieldClosure p) dep,
      quotient = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : WittCoordinatePolynomial (PrimeFieldClosure p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have hfactor : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * quotient = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * hfactor +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * hquotient
  -- Discard terms strictly above x and translate the retained part back.
  obtain ⟨H', hlo⟩ : ∃ H' : WittCoordinatePolynomial (PrimeFieldClosure p) dep,
      H' = ∑ a ∈ quotient.support.filter (fun a => indexWeight p 1 a ≤ x), monomial a (quotient.coeff a) := ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ : ∃ tail : WittCoordinatePolynomial (PrimeFieldClosure p) dep,
      tail = ∑ a ∈ quotient.support.filter (fun a => ¬indexWeight p 1 a ≤ x), monomial a (quotient.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : quotient = H' + tail := by
    rw [hlo, htail, Finset.sum_filter_add_sum_filter_not]
    exact quotient.as_sum
  have hloWeight : H' ∈ weightAtMost p dep (PrimeFieldClosure p) 1 x := hlo ▸ Submodule.sum_mem _ fun a ha =>
    mem_weightAtMost_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have htailWeight : tail ∈ weightAbove p dep (PrimeFieldClosure p) 1 x := htail ▸ Submodule.sum_mem _ fun a ha =>
    mem_weightAbove_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + tail * F' := by
    linear_combination (-1 : WittCoordinatePolynomial (PrimeFieldClosure p) dep) * key + F' * hsplit
  refine ⟨translateWitt dep (PrimeFieldClosure p) (-y) H', translate_mem_weightAtMost (-y) hloWeight, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, translate_neg_cancel, ← hF', ← hG', e]
  refine Submodule.add_mem _ (weightAbove_of_weightAtLeast (hxk.trans_eq (add_zero _).symm)
    (mul_mem_weightAtLeast (pow_mem_weightAtLeast huWeight k) (weightAtLeast_zero G'))) ?_
  simpa using mul_mem_weightAbove htailWeight (weightAtLeast_zero F')

end RationalAbcReading.LocalEstimate
