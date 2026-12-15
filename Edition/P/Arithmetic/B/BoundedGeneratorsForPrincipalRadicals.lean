/- Reading edition
Rewrites the trace criterion for sums over order generators, encodes it as a linear
system, and proves the radical of a principal ideal in a bounded order has boundedly sized
generators.
-/

module
public import P.Arithmetic.F.FractionFieldOfParametersAndTraceRadical
public import P.Arithmetic.R.RationalAdjoinRelationGenerators

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Order
open MvPolynomial ArithmeticCore.V.Vojta

variable (E : IndependentParameterField)

theorem mem_span_rationalAdjoin_iff {m : ℕ} (f : Fin m → E.K) {x : E.K} :
    x ∈ Submodule.span (rationalAdjoin E.y) (Set.range f) ↔
      ∃ a : Fin m → E.K, (∀ k, a k ∈ rationalAdjoin E.y) ∧ x = ∑ k, a k * f k := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

theorem sum_mem_radical_iff_trace (hTR : RadicalTraceCriterion) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (rationalAdjoin E.y) (Set.range z))
    (hAdjoinMem10 : ∀ l, z l ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (rationalAdjoin E.y) x →
      aeval E.y D * x ∈ O) (a : Fin g → E.K) (ha : ∀ k, a k ∈ rationalAdjoin E.y) :
    (∃ n : ℕ, ∃ u ∈ O, (∑ k, a k * z k) ^ n = aeval E.y D * u) ↔
      ∀ l i, ∃ c ∈ rationalAdjoin E.y,
        (∑ k, a k * relTrace E θ (z k * z l)) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  have hx : ∑ k, a k * z k ∈ O := (mem_order_iff_sum hO).mpr ⟨a, ha, rfl⟩
  have hEvalMem3 : ∀ l, z l ∈ O := fun l => by
    rw [← SetLike.mem_coe, hO]; exact Submodule.subset_span ⟨l, rfl⟩
  have hxL : ∑ k, a k * z k ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K) :=
    sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _
      (⟨a k, mem_gen_of_mem_rationalAdjoin (ha k)⟩ : gen E.y)) (hAdjoinMem10 k)
  have hStepError : ∀ l, relTrace E θ ((∑ k, a k * z k) * z l) = ∑ k, a k * relTrace E θ (z k * z l) := fun l => by
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact relTrace_linear_sum E θ a _ (fun k => mem_gen_of_mem_rationalAdjoin (ha k)) fun k => mul_mem (hAdjoinMem10 k) (hAdjoinMem10 l)
  rw [mem_radical_iff_trace_criterion E hTR hθ hO hAdjoinMem10 hD0 hint hx]
  constructor
  · intro h l i
    obtain ⟨c, hc, he⟩ := h (z l) (hEvalMem3 l) i
    exact ⟨c, hc, by rw [← hStepError]; exact he⟩
  · intro h w hw i
    obtain ⟨b, hb, rfl⟩ := (mem_order_iff_sum hO).mp hw
    choose c hc he using fun l => h l i
    refine ⟨∑ l, b l * c l, sum_mem fun l _ => mul_mem (hb l) (hc l), ?_⟩
    have hsum : relTrace E θ ((∑ k, a k * z k) * ∑ l, b l * z l) =
        ∑ l, b l * relTrace E θ ((∑ k, a k * z k) * z l) := by
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm _ (b _)]
      exact relTrace_linear_sum E θ b _ (fun l => mem_gen_of_mem_rationalAdjoin (hb l)) fun l => mul_mem hxL (hAdjoinMem10 l)
    rw [hsum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hStepError, mul_assoc, he l]
    ring


section Span
variable {G : ℕ → ℕ}

open Classical in
def radicalRelationVector {g : ℕ} (t : Fin g → Fin g → E.K) (coordMap13 : E.τ → E.K) (d : E.K) :
    (Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ) → E.K :=
  fun q => Sum.elim (fun k => t k q.2.1 * coordMap13 q.2.2) (fun p => if p = q.2 then -d else 0) q.1

theorem sum_mul_radicalRelationVector {g : ℕ} (t : Fin g → Fin g → E.K) (coordMap13 : E.τ → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin g × E.τ) → E.K) (l : Fin g) (i : E.τ) :
    ∑ q, a q * radicalRelationVector E t coordMap13 d (q, (l, i)) = (∑ k, a (Sum.inl k) * t k l) * coordMap13 i - d * a (Sum.inr (l, i)) := by
  classical
  simp only [radicalRelationVector, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]
  ring

theorem sum_sum_mul_comm {m g : ℕ} (e : Fin m → E.K) (β : Fin m → Fin g → E.K) (t : Fin g → E.K) :
    ∑ k, (∑ r, e r * β r k) * t k = ∑ r, e r * ∑ k, β r k * t k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem exists_bounded_radical_generators (hTR : RadicalTraceCriterion) (hG : Good G) (hS : TranscendenceBasisAlgSize G) (hK : BoundedLocalizedRelationGenerators G) {g : ℕ}
    {z : Fin g → E.K} {D : MvPolynomial E.τ ℤ} {O : Subring E.K} (hz : E.StructuralData g z) (hD : Bounded2 g D)
    (hD0 : D ≠ 0) (hO : (O : Set E.K) = Submodule.span (rationalAdjoin E.y) (Set.range z))
    (hint : ∀ x ∈ gen (Sum.elim E.y z), IsIntegral (rationalAdjoin E.y) x → aeval E.y D * x ∈ O) :
    ∃ j : Fin (G (G^[8] g)) → E.K, (∀ r, AlgOfSize2 (G^[13] g) E.y (j r)) ∧
      ∀ x, (x ∈ O ∧ ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
        x ∈ Submodule.span (rationalAdjoin E.y) (Set.range j) := by
  classical
  have hMAux8 := hS.1.1
  have hR := hS.1.2.1
  have hSigmaIntegral := hS.1.2.2.2.2.2.2.2.2.2.2.2
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (mem_order_iff_sum hO).mp O.one_mem
      simp at h1
    · exact h
  have hZero := hz.2.2 ⟨0, hg⟩
  have hYAlgOfSize : ∀ i, AlgOfSize2 (G g) E.y (E.y i) := (hMAux8 E g _ _ hZero hZero).2.2.2.2.1
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.iterate_growth_le_tower hij le_rfl
  have hτ : Fintype.card E.τ ≤ g := hz.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize2 (G^[n] g) E.y (E.y i) := fun n hn i =>
    alg_of_size_mono2 (hYAlgOfSize i) (hle 1 n hn)
  have hzs : ∀ n l, AlgOfSize2 (G^[n] g) E.y (z l) := fun n l => alg_of_size_mono2 (hz.2.2 l) (hle 0 n (Nat.zero_le n))
  obtain ⟨θ, hThetaAux22, hθs, hAlgebraic18, hDegreePull, hLeftMem⟩ := hSigmaIntegral E (G g) E.τ (Fin g) E.y z
    ⟨hτ.trans (hle 0 1 (by norm_num)), hτ.trans (hle 0 1 (by norm_num)), hYAlgOfSize⟩
    ⟨hτ.trans (hle 0 1 (by norm_num)), (Fintype.card_fin g).le.trans (hle 0 1 (by norm_num)), hzs 1⟩
    fun l => is_algebraic_of_alg_of_size E (hz.2.2 l)
  have hθ : IsIntegral (gen E.y) θ := hAlgebraic18.isIntegral
  have hAdjoinMem : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), x ∈ gen (Sum.elim E.y z) := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)).restrictScalars ℚ := hx
    rw [IntermediateField.adjoin_adjoin_left] at hx'
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hx'
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inr l, rfl⟩) hThetaAux22
  have hIntegral41 : ∀ x ∈ IntermediateField.adjoin (gen E.y) ({θ} : Set E.K), IsIntegral (rationalAdjoin E.y) x →
      aeval E.y D * x ∈ O := fun x hx hxi => hint x (hAdjoinMem x hx) hxi
  have hStrictAtK : ∀ k l, AlgOfSize2 (G^[7] g) E.y (relTrace E θ (z k * z l)) := fun k l => by
    have h := alg_of_size_relTrace E hG hS hθ (s := G^[2] g) (hg.trans_le (hle 0 2 (by norm_num)))
      (hτ.trans (hle 0 2 (by norm_num))) hθs hDegreePull (mul_mem (hLeftMem k) (hLeftMem l))
      (alg_of_size_mono2 (hMAux8 E g _ _ (hz.2.2 k) (hz.2.2 l)).2.1 (hle 1 2 (by norm_num)))
    rwa [← Function.iterate_add_apply] at h
  have h2g : 2 * g ≤ G g := by rw [two_mul]; exact hG.val_add_le (i := 0) le_rfl le_rfl
  have hDegreeLe : ∀ i, AlgOfSize2 (G^[2] g) E.y (aeval E.y (pderiv i D)) := fun i =>
    alg_of_size_aeval hR E hYAlgOfSize (bounded_mono178 (bounded_pderiv hD i) h2g)
  have hd : AlgOfSize2 (G^[2] g) E.y (aeval E.y D) :=
    alg_of_size_aeval hR E hYAlgOfSize (bounded_mono178 hD (hle 0 1 (by norm_num)))
  have hdEstimate : AlgOfSize2 (G^[7] g) E.y (aeval E.y D) := alg_of_size_mono2 hd (hle 2 7 (by norm_num))
  have hAuxBound : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have hOneLeCard2 : Fintype.card (Fin g ⊕ (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.val_prod_le_add (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.val_add_le (hle 0 1 (by norm_num)) h1
    exact h2.trans (hle 2 8 (by norm_num))
  have hCardSum2 : Fintype.card ((Fin g ⊕ (Fin g × E.τ)) × (Fin g × E.τ)) ≤ G^[8] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : g * Fintype.card E.τ ≤ G^[1] g := hG.val_prod_le_add (i := 0) le_rfl hτ
    have h2 : g + g * Fintype.card E.τ ≤ G^[2] g := hG.val_add_le (hle 0 1 (by norm_num)) h1
    have h3 : (g + g * Fintype.card E.τ) * (g * Fintype.card E.τ) ≤ G^[3] g :=
      hG.val_prod_le_add h2 (h1.trans (hle 1 2 (by norm_num)))
    exact h3.trans (hle 3 8 (by norm_num))
  have hfv : E.StructuralData (G^[8] g) (radicalRelationVector E (fun k l => relTrace E θ (z k * z l))
      (fun i => aeval E.y (pderiv i D)) (aeval E.y D)) := by
    refine ⟨hτ.trans (hle 0 8 (by norm_num)), hCardSum2, ?_⟩
    rintro ⟨k | p, l, i⟩
    · rw [← hAuxBound]
      exact (hMAux8 E (G^[7] g) _ _ (hStrictAtK k l) (alg_of_size_mono2 (hDegreeLe i) (hle 2 7 (by norm_num)))).2.1
    · simp only [radicalRelationVector, Sum.elim_inr]
      rw [← hAuxBound]
      split_ifs
      · exact (hMAux8 E (G^[7] g) _ _ hdEstimate hdEstimate).2.2.1
      · simpa using (hMAux8 E (G^[7] g) _ _ hdEstimate hdEstimate).2.2.2.2.2 0 (by simp)
  have hfy : E.StructuralData (G^[8] g) E.y :=
    ⟨hτ.trans (hle 0 8 (by norm_num)), hτ.trans (hle 0 8 (by norm_num)), hy 8 (by norm_num)⟩
  obtain ⟨b, hb, hSolution, imported_bound_spec⟩ := exists_bounded_relation_generators2 hK E E.y _ hfy hfv hOneLeCard2
  have hβ : ∀ r q, AlgOfSize2 (G^[10] g) E.y (aeval E.y (b r q)) := fun r q => by
    have h := alg_of_size_aeval hR E (g := G^[9] g) (hy 9 (by norm_num))
      (by simpa [Function.iterate_succ_apply'] using hb r q)
    simpa [Function.iterate_succ_apply'] using h
  have hj : ∀ r, AlgOfSize2 (G^[13] g) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have h := alg_of_size_sum hR E (g := G^[11] g) (fun k => by
      have h' := (hMAux8 E (G^[10] g) _ _ (hβ r (Sum.inl k)) (hzs 10 k)).2.1
      simpa [Function.iterate_succ_apply'] using h') (hg.trans_le (hle 0 11 (by norm_num)))
    refine alg_of_size_mono2 h ?_
    rw [Fintype.card_fin, show G^[13] g = G (G^[12] g) from Function.iterate_succ_apply' G 12 g]
    exact hG.1 (hG.val_add_le le_rfl (hle 0 11 (by norm_num)))
  refine ⟨fun r => ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hj, fun x => ?_⟩
  rw [mem_span_rationalAdjoin_iff]
  constructor
  · rintro ⟨hXIntegral, hMemRadical⟩
    obtain ⟨a, ha, rfl⟩ := (mem_order_iff_sum hO).mp hXIntegral
    choose c hc hce using (sum_mem_radical_iff_trace E hTR hθ hO hLeftMem hD0 hIntegral41 a ha).mp hMemRadical
    obtain ⟨e, he, hae⟩ := imported_bound_spec (Sum.elim a fun p => c p.1 p.2) (by rintro (k | p) <;> simp [ha, hc])
      (by
        rintro ⟨l, i⟩
        rw [sum_mul_radicalRelationVector]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hce l i]
        ring)
    refine ⟨e, he, ?_⟩
    rw [← sum_sum_mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hae (Sum.inl k)
    simp only [Sum.elim_inl] at h
    rw [h]
  · rintro ⟨e, he, rfl⟩
    rw [← sum_sum_mul_comm]
    have ha : ∀ k, ∑ r, e r * aeval E.y (b r (Sum.inl k)) ∈ rationalAdjoin E.y := fun k =>
      sum_mem fun r _ => mul_mem (he r) (aeval_int_mem_rationalAdjoin _)
    refine ⟨(mem_order_iff_sum hO).mpr ⟨_, ha, rfl⟩, (sum_mem_radical_iff_trace E hTR hθ hO hLeftMem hD0 hIntegral41 _ ha).mpr
      fun l i => ⟨∑ r, e r * aeval E.y (b r (Sum.inr (l, i))),
        sum_mem fun r _ => mul_mem (he r) (aeval_int_mem_rationalAdjoin _), ?_⟩⟩
    have hr : ∀ r, (∑ k, aeval E.y (b r (Sum.inl k)) * relTrace E θ (z k * z l)) * aeval E.y (pderiv i D) =
        aeval E.y D * aeval E.y (b r (Sum.inr (l, i))) := fun r => by
      have h := hSolution r (l, i)
      rw [sum_mul_radicalRelationVector] at h
      linear_combination h
    rw [sum_sum_mul_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, hr r]
    ring

end Span

end ArithmeticCore.Specialization12.Order
