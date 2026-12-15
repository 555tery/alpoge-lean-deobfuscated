/- Reading edition
Combines a maximal independent subfamily, minimal polynomial degree bounds and finite
monomial spans to obtain bounded quotient representations over field generators.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

section Bounded
variable {σ : Type}

private def coeffL1Norm5 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_l1_norm_eq_sum_of_support_subset6 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    coeffL1Norm5 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem coeff_l1_norm_add_le10 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm5 (P + Q) ≤ coeffL1Norm5 P + coeffL1Norm5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset6 (support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset6 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset6 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_l1_norm_monomial4 (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm5 (monomial m c) = c.natAbs := by
  classical
  unfold coeffL1Norm5
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem coeff_l1_norm_sum_le10 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    coeffL1Norm5 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffL1Norm5 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm5]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeff_l1_norm_add_le10 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_l1_norm_mul_le6 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm5 (P * Q) ≤ coeffL1Norm5 P * coeffL1Norm5 Q := by
  calc coeffL1Norm5 (P * Q)
      = coeffL1Norm5 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coeff_l1_norm_sum_le10 _ _).trans <| Finset.sum_le_sum fun a _ => (coeff_l1_norm_sum_le10 _ _).trans
          (Finset.sum_le_sum fun b _ => (coeff_l1_norm_monomial4 _ _).le)
    _ = coeffL1Norm5 P * coeffL1Norm5 Q := by
        simp only [coeffL1Norm5, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem bounded_one (a : ℕ) : Bounded2 a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (coeff_l1_norm_monomial4 0 1).trans_le Nat.one_le_two_pow

private theorem bounded_mono76 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_mul21 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le6 P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem bounded_prod11 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded2 a (f j)) : Bounded2 (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_one (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact bounded_mul21 (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bounded_sum9 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, Bounded2 a (f j)) : Bounded2 (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (coeff_l1_norm_sum_le10 s f).trans ?_⟩
  calc ∑ j ∈ s, coeffL1Norm5 (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem bounded_rename_of_injective12 {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) : Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem bounded_X_pow {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    Bounded2 a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (coeff_l1_norm_monomial4 _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section AuxLemmas13

private theorem exists_indep_subfamily_algebraic {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
    ∃ s : Finset ι, AlgebraicIndependent ℚ (fun i : s => w i) ∧
      ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : s => w i)) (w l) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => AlgebraicIndepOn ℚ w ↑s
  have hT : ∀ s : Finset ι, s ∈ T ↔ AlgebraicIndepOn ℚ w ↑s := by simp [T]
  have h0 : (∅ : Finset ι) ∈ T := by
    rw [hT]
    simpa [AlgebraicIndepOn] using (algebraicIndependent_empty_iff ℚ K).2 (algebraMap ℚ K).injective
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, h0⟩
  have hs' : AlgebraicIndepOn ℚ w (s : Set ι) := (hT s).1 hs
  refine ⟨s, hs', fun l => ?_⟩
  by_contra h
  by_cases hl : l ∈ s
  · exact h (isAlgebraic_algebraMap (⟨w l, Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range fun i : s => w i)))
  · have hi : AlgebraicIndepOn ℚ w (insert l (s : Set ι)) :=
      hs'.insert (by rwa [Set.image_eq_range])
    have := hmax (insert l s) ((hT _).2 (by simpa using hi))
    rw [Finset.card_insert_of_notMem hl] at this
    omega

private theorem integral_minpoly_degree_of_relation {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (hWitness : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have hVal2 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have hDataZ : AlgebraicIndependent ℤ v := hWitness.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply hDataZ
    simpa [hVal2] using congrArg Subtype.val hpq
  set p := (optionEquivLeft ℤ σ H).map φ
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff hφ).2 ((optionEquivLeft ℤ σ).injective.ne (by simpa using hH))
  have hpa : Polynomial.aeval a p = 0 := by
    rw [← ha]
    clear ha hp0 hH
    induction H using MvPolynomial.induction_on with
    | C r => simp [p]
    | add P Q hP hQ => simp_all [p]
    | mul_X P o hP => cases o <;> simp_all [p, optionEquivLeft_X_none, optionEquivLeft_X_some]
  refine ⟨IsAlgebraic.isIntegral (show IsAlgebraic (gen v) a from ⟨p, hp0, hpa⟩), ?_⟩
  calc (minpoly (gen v) a).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hp0 hpa)
    _ ≤ (optionEquivLeft ℤ σ H).natDegree := Polynomial.natDegree_map_le
    _ ≤ H.totalDegree := by rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree H none

private theorem mem_span_bounded_powers_of_mem_adjoin {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have hMonomialMem3 : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
    intro l n α
    set q := minpoly F (w l)
    have hlt : (Polynomial.X ^ n %ₘ q).natDegree < D :=
      (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic (hw l).1) (minpoly.ne_one _ _)).trans_le
        (hw l).2
    have hn : w l ^ n = Polynomial.aeval (w l) (Polynomial.X ^ n %ₘ q) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F (w l))]; simp
    rw [hn, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α l i, ?_⟩)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hmul : ∀ l, ∀ b ∈ S, w l * b ∈ S := by
    intro l b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨α, rfl⟩ := hb
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, ← pow_succ']
      exact hMonomialMem3 l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have imported_bound_spec : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using imported_bound_spec 1 h1

end AuxLemmas13

section TranscendenceBasisAlgSize

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, bounded_mono76 h hb, h0⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, bounded_mono76 h ha, bounded_mono76 h hb, h0, h1⟩

private theorem quot_of_size_of_injective_subfamily {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : QuotOfSize2 g (w ∘ f) x) :
    QuotOfSize2 g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, bounded_rename_of_injective12 hf ha, bounded_rename_of_injective12 hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem quot_of_size_sum_mul_aeval {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, QuotOfSize2 e w (c j))
    (hm : ∀ j, Bounded2 d (m j)) :
    QuotOfSize2 (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have hProdBound : ∀ s : Finset μ, Bounded2 (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    bounded_mono76 ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (bounded_prod11 _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact bounded_mono76 (by rw [Finset.card_univ])
      (bounded_sum9 _ _ fun j _ => bounded_mul21 (bounded_mul21 (ha j) (hProdBound _)) (hm j))
  · exact bounded_mono76 (by omega) (hProdBound Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem self_lt_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem iterate_le_iterate_of_le18 {G : ℕ → ℕ} (hG : Good G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (self_lt_growth3 hG g).le h

private theorem add_mul_pow_le_next_iterate3 {G : ℕ → ℕ} (hG : Good G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have hMonomialMem3 : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, hMonomialMem3⟩

private theorem growth_and_succ_le_iterate_succ {G : ℕ → ℕ} (hG : Good G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (self_lt_growth3 hG _)⟩

end TranscendenceBasisAlgSize

theorem quot_bound_of_span_and_base_bounds : GeneratedFieldQuotientReduction := by
  intro G G' hGG' hResult2 hSize5 hBase2 hSpan4 E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := exists_indep_subfamily_algebraic w
  let v : s → E.K := fun i => w i
  let E' : IndependentParameterField := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → AlgOfSize2 h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → AlgOfSize2 (G (h + 1)) v a := by
    intro h a hgh ha hWitness19
    refine hSize5 E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact alg_of_size_mono2 (Nat.le_succ h) ha
      · exact alg_of_size_mono2 (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h hWitness19
  set D := G (g + 1) with hDDef
  have hdeg : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, hErrorBound, hHNonneg⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (integral_minpoly_degree_of_relation hs hH hHNonneg).imp_right fun h => h.trans hErrorBound.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (self_lt_growth3 hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (hdeg l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have hMemAdjoin3 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (hdeg l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have hMon : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have hMonomialBound : ∀ α, Bounded2 (g * D) (mon α) := fun α =>
    bounded_mono76 (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (bounded_prod11 _ _ fun l _ => bounded_X_pow l (α l).2.le)
  set h2 := g * D + g with hhAux
  have hGLeSecond : g ≤ h2 := Nat.le_add_left g _
  have hStrict := self_lt_growth3 hG h2
  have hz : ∀ α, AlgOfSize2 (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (hGLeSecond.trans hStrict.le) ?_ (hint _ ?_)
    · exact (hResult2 E h2 ι).1 w (z α) (fun l => alg_of_size_mono2 hGLeSecond (hw.2.2 l))
        ⟨mon α, 1, bounded_mono76 (Nat.le_add_right _ _) (hMonomialBound α), bounded_one _, by simp,
          by rw [map_one, one_mul, hMon]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with hhAux2
  set h4 := h3 + D ^ g with hTwoPowLe2
  have hProdLt := self_lt_growth3 hG (G h2 + 1)
  have hGLeFourth : g ≤ h4 := by omega
  have hxv : AlgOfSize2 h4 v x :=
    alg_of_size_mono2 ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x hMemAdjoin3))
  have hCardFunctions : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := hSpan4 E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans hGLeFourth, hCardFunctions.trans (Nat.le_add_left _ _),
      fun α => alg_of_size_mono2 (Nat.le_add_right _ _) (hz α)⟩ hxv (mem_span_bounded_powers_of_mem_adjoin w hD hdeg hMemAdjoin3)
  have hGrowthFourth := self_lt_growth3 hG h4
  have hq : ∀ α, QuotOfSize2 (G (G h4)) w (c α) := fun α =>
    quot_of_size_of_injective_subfamily Subtype.val_injective
      (hBase2 E' (G h4) (c α) ((hcs.trans hGLeFourth).trans hGrowthFourth.le) (hc α).1 (hc α).2)
  have hfin := quot_of_size_sum_mul_aeval c mon hq hMonomialBound
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [hMon]; exact hxc.symm] at hfin
  refine quot_of_size_mono ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (iterate_le_iterate_of_le18 hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (growth_and_succ_le_iterate_succ hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (growth_and_succ_le_iterate_succ hG a1).1
  have a3 : g * D ≤ G^[3] g := (add_mul_pow_le_next_iterate3 hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have hFirstAux7 : D ^ g ≤ G^[3] g := (add_mul_pow_le_next_iterate3 hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have hMulLeftLe : h2 ≤ G^[4] g := (add_mul_pow_le_next_iterate3 hG a3 (up (i := 0) le_rfl (by omega))).1
  have hGrowth10 : G h2 + 1 ≤ G^[6] g := (growth_and_succ_le_iterate_succ hG (growth_and_succ_le_iterate_succ hG hMulLeftLe).1).2
  have hNext2 : h4 ≤ G^[8] g := (add_mul_pow_le_next_iterate3 hG (growth_and_succ_le_iterate_succ hG hGrowth10).1 (up hFirstAux7 (by omega))).1
  have hIterLe4 : G (G h4) ≤ G^[10] g := (growth_and_succ_le_iterate_succ hG (growth_and_succ_le_iterate_succ hG hNext2).1).1
  have heightThreshold2 : Fintype.card (ι → Fin D) ≤ G^[10] g := up (hCardFunctions.trans hFirstAux7) (by omega)
  have hIter2 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (add_mul_pow_le_next_iterate3 hG (up hIterLe4 (by omega)) (add_mul_pow_le_next_iterate3 hG hIterLe4 heightThreshold2).2.1).1
  have hSizeOneLeThree := (add_mul_pow_le_next_iterate3 hG hIter2 (up a3 (by omega))).1
  exact ((add_mul_pow_le_next_iterate3 hG hSizeOneLeThree (up heightThreshold2 (by omega))).1.trans (iterate_le_iterate_of_le18 hG g (by omega))).trans
    (hGG'.2 g)

end ArithmeticCore.V.Vojta.Size2
