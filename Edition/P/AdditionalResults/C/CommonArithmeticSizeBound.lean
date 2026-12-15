/- Reading edition
Constructs a single number field generator and a common arithmetic size bound for
projective equations, differential forms, group laws and auxiliary polynomials.
-/

import P.Consequences.E.EffectiveSubgroupAndCosetBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates

noncomputable section
namespace AbelianSetting2.DivisionCosetBoundTransfer
open NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

private def size {σ : Type} (q : MvPolynomial σ ℤ) : ℕ :=
  q.totalDegree + ArithmeticCore.V.Vojta.coeffL1Norm q

private lemma bounded_of_size_le {σ : Type} {q : MvPolynomial σ ℤ} {g : ℕ} (h : size q ≤ g) :
    ArithmeticCore.V.Vojta.Bounded2 g q := by
  unfold size at h
  have := Nat.lt_two_pow_self (n := g)
  exact ArithmeticCore.V.Vojta.bounded_iff.mpr ⟨by omega, by omega⟩

private lemma exists_nat_mul_mem_adjoin_int {k : Type} [Field k] [CharZero k] (α : k) {s : k}
    (hs : s ∈ Algebra.adjoin ℚ {α}) : ∃ m : ℕ, 0 < m ∧ (m : k) * s ∈ Algebra.adjoin ℤ {α} := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, one_pos, by rw [Nat.cast_one, one_mul]; exact Algebra.self_mem_adjoin_singleton ℤ α⟩
  | algebraMap c =>
    refine ⟨c.den, c.den_pos, ?_⟩
    have hc : (c.den : k) * algebraMap ℚ k c = (c.num : k) := by
      rw [eq_ratCast]
      exact_mod_cast Rat.den_mul_eq_num c
    rw [hc]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e : ((m * n : ℕ) : k) * (x + y) = (n : k) * ((m : k) * x) + (m : k) * ((n : k) * y) := by
      push_cast
      ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ n) hx) (mul_mem (natCast_mem _ m) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e : ((m * n : ℕ) : k) * (x * y) = ((m : k) * x) * ((n : k) * y) := by
      push_cast
      ring
    rw [e]
    exact mul_mem hx hy

private lemma inv_nat_mem_adjoin_int_add_inv {k : Type} [Field k] [CharZero k] {α : k} (hα : IsIntegral ℤ α) {N : ℕ}
    (hN : 0 < N) : (N : k)⁻¹ ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := by
  have hNBound : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨f, hfm, hf⟩ := hα
  have hθ : α + (N : k)⁻¹ ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := Algebra.self_mem_adjoin_singleton ℤ _
  have hWitness : (N : k) * α = (N : k) * (α + (N : k)⁻¹) - 1 := by
    field_simp
    ring
  have hMem : (N : k) * α ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := by
    rw [hWitness]
    exact sub_mem (mul_mem (natCast_mem _ _) hθ) (one_mem _)
  have hrel : α ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) * α ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hfm.coeff_natDegree] at hf
    simp only [eq_intCast, Int.cast_one, one_mul] at hf
    rw [add_comm]
    exact hf
  have hvSpec : ((N : k) * α) ^ f.natDegree = (N : k) * -∑ i ∈ Finset.range f.natDegree,
      (f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) * ((N : k) * α) ^ i := by
    have e : ∀ i ∈ Finset.range f.natDegree, (N : k) * ((f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) *
        ((N : k) * α) ^ i) = (N : k) ^ f.natDegree * ((f.coeff i : k) * α ^ i) := by
      intro i hi
      have hi' : f.natDegree = (f.natDegree - 1 - i) + 1 + i := by
        have := Finset.mem_range.mp hi
        omega
      conv_rhs => rw [hi', pow_add, pow_succ]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, mul_pow,
      eq_neg_of_add_eq_zero_left hrel]
    ring
  have hwAux4 : -∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) *
      ((N : k) * α) ^ i ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} :=
    neg_mem (sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _))
      (pow_mem hMem _))
  have hSAuxiliary : ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i * (-1 : k) ^ (f.natDegree - 1 - i) ∈
      Algebra.adjoin ℤ {α + (N : k)⁻¹} :=
    sum_mem fun i _ => mul_mem (pow_mem hMem _) (pow_mem (neg_mem (one_mem _)) _)
  have hg := geom_sum₂_mul ((N : k) * α) (-1 : k) f.natDegree
  have hsq : (-1 : k) ^ f.natDegree * (-1 : k) ^ f.natDegree = 1 := by
    rw [← mul_pow]
    norm_num
  have key : (N : k)⁻¹ = (-1 : k) ^ f.natDegree * ((-∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) *
      (N : k) ^ (f.natDegree - 1 - i) * ((N : k) * α) ^ i) - (α + (N : k)⁻¹) *
      ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i * (-1 : k) ^ (f.natDegree - 1 - i)) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hNBound]
    linear_combination (-(-1 : k) ^ f.natDegree) * hvSpec + (-(-1 : k) ^ f.natDegree) * hg +
      ((-1 : k) ^ f.natDegree * ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i *
        (-1 : k) ^ (f.natDegree - 1 - i)) * hWitness + hsq
  have hmem := mul_mem (pow_mem (neg_mem (one_mem _)) f.natDegree) (sub_mem hwAux4 (mul_mem hθ hSAuxiliary))
  rwa [← key] at hmem

private lemma adjoin_eq_top_of_generator_mem_adjoin2 {k : Type} [Field k] [CharZero k] {β γ : k}
    (hβ : IntermediateField.adjoin ℚ {β} = ⊤) (h : β ∈ IntermediateField.adjoin ℚ {γ}) :
    IntermediateField.adjoin ℚ {γ} = ⊤ := by
  rw [eq_top_iff, ← hβ]
  exact IntermediateField.adjoin_simple_le_iff.2 h

private lemma exists_primitive_element_integral_adjoin (k : Type) [Field k] [NumberField k] (S : Finset k) :
    ∃ θ : k, IntermediateField.adjoin ℚ {θ} = ⊤ ∧ ∀ s ∈ S, s ∈ Algebra.adjoin ℤ {θ} := by
  classical
  obtain ⟨thetaZero, hθ₀⟩ := Field.exists_primitive_element ℚ k
  have halg : IsAlgebraic ℤ thetaZero := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ thetaZero)
  obtain ⟨y, hy0, hyIntegral⟩ := halg.exists_integral_multiple
  have hy : (y : k) ≠ 0 := Int.cast_ne_zero.mpr hy0
  have hAdjoinTop3 : IntermediateField.adjoin ℚ {y • thetaZero} = ⊤ := by
    refine adjoin_eq_top_of_generator_mem_adjoin2 hθ₀ ?_
    have e : thetaZero = algebraMap ℚ k ((y : ℚ)⁻¹) * (y • thetaZero) := by
      rw [zsmul_eq_mul, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
    have hm' := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {y • thetaZero}) ((y : ℚ)⁻¹))
      (IntermediateField.mem_adjoin_simple_self ℚ (y • thetaZero))
    rwa [← e] at hm'
  have hmem : ∀ s : k, s ∈ Algebra.adjoin ℚ {y • thetaZero} := fun s => by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ (y • thetaZero)),
      hAdjoinTop3]
    trivial
  choose m hm hms using fun s => exists_nat_mul_mem_adjoin_int (y • thetaZero) (hmem s)
  have hN : 0 < ∏ s ∈ S, m s := Finset.prod_pos fun s _ => hm s
  have hinv := inv_nat_mem_adjoin_int_add_inv hyIntegral hN
  have hα : y • thetaZero ∈ Algebra.adjoin ℤ {y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹} := by
    have e : y • thetaZero = (y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹) - ((∏ s ∈ S, m s : ℕ) : k)⁻¹ := by ring
    have hm' := sub_mem (Algebra.self_mem_adjoin_singleton ℤ (y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹)) hinv
    rwa [← e] at hm'
  refine ⟨y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹, adjoin_eq_top_of_generator_mem_adjoin2 hAdjoinTop3 ?_, fun s hs => ?_⟩
  · have e : y • thetaZero = (y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹) -
        algebraMap ℚ k ((∏ s ∈ S, m s : ℕ) : ℚ)⁻¹ := by
      rw [map_inv₀, map_natCast]
      ring
    have hm' := sub_mem (IntermediateField.mem_adjoin_simple_self ℚ (y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹))
      (IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ {y • thetaZero + ((∏ s ∈ S, m s : ℕ) : k)⁻¹}) ((∏ s ∈ S, m s : ℕ) : ℚ)⁻¹)
    rwa [← e] at hm'
  · have hNBound3 : ((∏ t ∈ S, m t : ℕ) : k) = ((∏ t ∈ S.erase s, m t : ℕ) : k) * (m s : k) := by
      rw [← Nat.cast_mul, Finset.prod_erase_mul _ _ hs]
    have hmCastNeZero2 : (m s : k) ≠ 0 := Nat.cast_ne_zero.mpr (hm s).ne'
    have hP0 : ((∏ t ∈ S.erase s, m t : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun t _ => hm t).ne'
    have e : s = ((∏ t ∈ S.erase s, m t : ℕ) : k) * ((∏ t ∈ S, m t : ℕ) : k)⁻¹ * ((m s : k) * s) := by
      rw [hNBound3]
      field_simp
    rw [e]
    exact mul_mem (mul_mem (natCast_mem _ _) hinv)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hα) (hms s))

private lemma exists_int_polynomial_lift2 {k τ : Type} [Field k] {θ : k} {p : MvPolynomial τ k}
    (h : ∀ m, p.coeff m ∈ Algebra.adjoin ℤ {θ}) :
    ∃ q : MvPolynomial (Option τ) ℤ, aeval (fun o : Option τ => o.elim (C θ) X) q = p := by
  classical
  let φ : MvPolynomial (Option τ) ℤ →ₐ[ℤ] MvPolynomial τ k := aeval fun o : Option τ => o.elim (C θ) X
  have hC : ∀ c ∈ Algebra.adjoin ℤ {θ}, C c ∈ φ.range := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨X none, by simp [φ]⟩
    | algebraMap n => exact ⟨C n, by simp [φ]⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have hX : ∀ i, (X i : MvPolynomial τ k) ∈ φ.range := fun i => ⟨X (some i), by simp [φ]⟩
  have hp : p ∈ φ.range := by
    rw [p.as_sum]
    refine sum_mem fun m _ => ?_
    rw [monomial_eq, Finsupp.prod]
    exact mul_mem (hC _ (h m)) (prod_mem fun i _ => pow_mem (hX i) _)
  obtain ⟨q, hq⟩ := hp
  exact ⟨q, hq⟩

private lemma coeff_mem_adjoin_int_of_coeffs_subset {k τ κ : Type} [Field k] [DecidableEq k] [Fintype κ] {θ : k} {S : Finset k}
    (p : κ → MvPolynomial τ k) (hS : (Finset.univ.biUnion fun x => (p x).coeffs) ⊆ S)
    (hθ : ∀ s ∈ S, s ∈ Algebra.adjoin ℤ {θ}) (x : κ) (m : τ →₀ ℕ) :
    (p x).coeff m ∈ Algebra.adjoin ℤ {θ} := by
  classical
  by_cases h0 : (p x).coeff m = 0
  · rw [h0]
    exact zero_mem _
  · exact hθ _ (hS (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, coeff_mem_coeffs m h0⟩))

theorem exists_uniform_size_bound {k : Type} [Field k] [NumberField k] {r : ℕ} {ι ι' : Type} [Fintype ι] [Finite ι']
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) (G : ω.importedGroupLaw)
    (σ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∃ (g : ℕ) (θ : k), DataOfSize2 g θ ρ ω ∧ G.LawsOfSize2 g θ ∧ ∀ i, Sized2 g θ (σ i) := by
  classical
  let := Fintype.ofFinite ι'
  let poly : ι ⊕ ι' ⊕ (Fin ω.g × Fin (r + 1) × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k :=
    Sum.elim ρ (Sum.elim σ fun x => ω.c x.1 x.2.1 x.2.2)
  let law : Fin G.n × Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k := fun x => G.law x.1 x.2
  obtain ⟨θ, hθ, hmem⟩ := exists_primitive_element_integral_adjoin k
    ((Finset.univ.biUnion fun x => (poly x).coeffs) ∪ Finset.univ.biUnion fun x => (law x).coeffs)
  choose q hq using fun x => exists_int_polynomial_lift2 (coeff_mem_adjoin_int_of_coeffs_subset poly Finset.subset_union_left hmem x)
  choose q' hq' using fun x => exists_int_polynomial_lift2 (coeff_mem_adjoin_int_of_coeffs_subset law Finset.subset_union_right hmem x)
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aeval (fun _ => θ) μ = 0 := by
    obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ θ)
    refine ⟨(uniqueAlgEquiv ℤ Unit).symm p,
      (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).symm.injective).mpr hp0, ?_⟩
    rw [MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv_symm, ← Polynomial.aeval_def, hp]
  let g := size μ + ∑ x, size (q x) + ∑ x, size (q' x) + Fintype.card ι + (r + 1) + ω.M + ω.g
  have hQUpper8 : ∀ x, size (q x) ≤ g := fun x => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q j))) (Finset.mem_univ x)
    omega
  have hSizeLe15 : ∀ x, size (q' x) ≤ g := fun x => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (size (q' j))) (Finset.mem_univ x)
    omega
  refine ⟨g, θ, ⟨hθ, ⟨μ, hμ0, bounded_of_size_le (by omega), hμ⟩, by omega, by omega, by omega, by omega,
      fun i => ⟨q (Sum.inl i), bounded_of_size_le (hQUpper8 _), hq _⟩,
      fun a b l => ⟨q (Sum.inr (Sum.inr (a, b, l))), bounded_of_size_le (hQUpper8 _), hq _⟩⟩,
    fun j l => ⟨q' (j, l), bounded_of_size_le (hSizeLe15 _), hq' _⟩,
    fun i => ⟨q (Sum.inr (Sum.inl i)), bounded_of_size_le (hQUpper8 _), hq _⟩⟩

end AbelianSetting2.DivisionCosetBoundTransfer
