/- Reading edition
Bounds univariate polynomial coefficients and monic polynomials, shows elements lie in the
span of primitive element powers, and derives size bounds for algebraic generators over an
independent family.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.I.IntegralGeneratorForFiniteExtensions
public import P.Vojta.F.FiniteExtensionOverFrameParameters
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_mul_le coeff_l1_norm_neg coeff_l1_norm_one coeff_l1_norm_monomial)
open ArithmeticCore.V.Derivations2 (eval_at_root_eq_eval_map eval_params_and_vars_mem_adjoin finiteDimensional_adjoin_frame)

private theorem self_le_iterate4 {G : ℕ → ℕ} (hG : Good G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem iterate_le_iterate_of_le12 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := self_le_iterate4 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem succ_mul_le_growth {G : ℕ → ℕ} (hG : Good G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem bounded_mono62 {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : Bounded2 h P) : Bounded2 h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem algOfSize_mono18 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : AlgOfSize2 h y x) : AlgOfSize2 h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono62 hh hb, he⟩

private theorem bounded_zero {σ : Type} (h : ℕ) : Bounded2 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_one {σ : Type} (h : ℕ) : Bounded2 h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [coeff_l1_norm_one]
    exact Nat.one_le_two_pow⟩

private theorem bounded_neg2 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 h P) :
    Bounded2 h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change coeffNatAbsSum5 (-P) ≤ 2 ^ h; rw [coeff_l1_norm_neg]; exact hP.2⟩

private theorem bounded_mul18 {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 h P)
    (hQ : Bounded2 h' Q) : Bounded2 (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_prod6 {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, Bounded2 h (b i)) : Bounded2 (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact bounded_one 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact bounded_mul18 (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem bounded_pow {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 h P) (k : ℕ) :
    Bounded2 (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact bounded_one 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact bounded_mul18 ih hP

private theorem bounded_X_pow {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    Bounded2 h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change coeffNatAbsSum5 (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, coeff_l1_norm_monomial]; exact Nat.one_le_two_pow⟩

private theorem univariateCoefficientBound_mono2 {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : UnivariateCoefficientBound h a) : UnivariateCoefficientBound h' a :=
  ⟨ha.1.trans hh, fun k => bounded_mono62 hh (ha.2 k)⟩

private theorem coeff_sum_C_mul_X_pow {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem univariate_bound_sum {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, Bounded2 h (f i)) :
    UnivariateCoefficientBound h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [coeff_sum_C_mul_X_pow]
  split_ifs
  exacts [hf _, bounded_zero h]

private theorem univariate_bound_monic {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, Bounded2 h (f i)) :
    UnivariateCoefficientBound h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (univariate_bound_sum f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using bounded_neg2 (hf ⟨k, hlt⟩)
  · simpa using bounded_one (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using bounded_zero (σ := σ) h

private theorem exists_bounded_common_denominator {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, QuotOfSize2 h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      Bounded2 ((d + 1) * h) q ∧ (∀ j, Bounded2 ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ hBetaNe10 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have hProdBound := bounded_prod6 Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at hProdBound
    exact bounded_mono62 (Nat.mul_le_mul_right _ (Nat.le_succ d)) hProdBound
  · refine bounded_mono62 ?_
      (bounded_mul18 (hα j) (bounded_prod6 (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hBetaNe10 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem mem_span_powers_of_primitive {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have hMon := minpoly.monic hint
  have hNonzero : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p hMon hNonzero).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem algOfSize_pow {G : ℕ → ℕ} (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {h j : ℕ} {θ : E.K}
    (hθ : AlgOfSize2 h E.y θ) (hj : j ≤ h) : AlgOfSize2 (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, bounded_X_pow () hj, bounded_one h, by simp, by simp⟩

private theorem algOfSize_aeval {G : ℕ → ℕ} (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {σ : Type}
    (v : σ → E.K) {h : ℕ} (hWitness : ∀ i, AlgOfSize2 h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : Bounded2 h q) :
    AlgOfSize2 (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ hWitness ⟨q, 1, hq, bounded_one h, by simp, by simp⟩

theorem generator_bound_holds : BoundedMonicRelationStatement := by
  intro G G' hGG' additionLawsExistIff g X τ γ ι _ _ _ y c w hS
  obtain ⟨hMAux8, hResult2, -, -, hQuot, hSpan4, -, -, -, -, -, hSigmaIntegral⟩ := additionLawsExistIff
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (iterate_le_iterate_of_le12 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => self_le_iterate4 hG k g
  have hStep17 : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    iterate_le_iterate_of_le12 hG hij le_rfl
  let E : IndependentParameterField := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have hvAlgOfSize : ∀ i, AlgOfSize2 g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have hGradedFamily : ∀ h, g ≤ h → E.StructuralData h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => algOfSize_mono18 hgh (hvAlgOfSize i)⟩
  have hfin : FiniteDimensional (gen v) X.K := finiteDimensional_adjoin_frame X γ c hS.base
  obtain ⟨theta2, -, hTheta2, hThetaAlg2, hDegreeBound5, hAdjoinJTop⟩ := hSigmaIntegral E g (γ ⊕ Fin X.s) ι v w (hGradedFamily g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) theta2).natDegree = d := ⟨_, rfl⟩
  rw [hd] at hDegreeBound5
  have hThetaIntegral2 : IsIntegral (gen v) theta2 := hThetaAlg2.isIntegral
  have hAdjoinTheta : IntermediateField.adjoin (gen v) {theta2} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {theta2}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {theta2})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact hAdjoinJTop l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := hDegreeBound5.trans (hStep17 (i := 1) g (by norm_num))
  have hPowNonnegPrime : ∀ j ≤ d, AlgOfSize2 (G^[2] g) y (theta2 ^ j) := fun j hj =>
    algOfSize_pow hResult2 E hTheta2 (hj.trans hDegreeBound5)
  obtain ⟨a, ha, hDecomp⟩ := hSpan4 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => theta2 ^ (j : ℕ))
    (theta2 ^ d) (hGradedFamily _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => hPowNonnegPrime j j.2.le⟩
    (hPowNonnegPrime d le_rfl) (mem_span_powers_of_primitive hThetaIntegral2 hAdjoinTheta hd.le _)
  have hQuotSize : ∀ j, QuotOfSize2 (G^[4] g) v (a j) := fun j =>
    hQuot E (G^[3] g) _ v (a j) (hGradedFamily _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, hQPowNe, hCommonDenom⟩ := exists_bounded_common_denominator v a hQuotSize
  have hdBound5 : d ≤ G^[4] g := hd₂.trans (hStep17 g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (succ_mul_le_growth hG hdBound5).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (succ_mul_le_growth hG (hdBound5.trans (hStep17 g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, hComparisonStep⟩ : ∃ ϑ, ϑ = aeval v q₀ * theta2 := ⟨_, rfl⟩
  obtain ⟨f, hF4⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, Bounded2 (G^[6] g) (f k) := fun k => by
    rw [hF4]
    refine bounded_mono62 ?_ (bounded_mul18 (hN k) (bounded_pow hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have hWMonic3 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have hTotalDegLe : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have hFrame : UnivariateCoefficientBound (G^[6] g) W :=
    hW ▸ univariate_bound_monic f (hdBound5.trans ((hStep17 g (by norm_num)))) hf
  have hRoot5 : evalCoeffPoly c X.T ϑ W = 0 := by
    simp only [evalCoeffPoly, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, hComparisonStep, mul_pow, hDecomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [hF4, map_mul, map_pow, ← hCommonDenom k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (eval_params_and_vars_mem_adjoin c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← hAdjoinTheta, IntermediateField.adjoin_simple_le_iff]
    have hThetaFactor2 : theta2 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change theta2 = (aeval v q₀)⁻¹ * ϑ
      rw [hComparisonStep, ← mul_assoc, inv_mul_cancel₀ hQPowNe, one_mul]
    rw [hThetaFactor2]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have hdeg : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank hThetaIntegral2,
      htop, hAdjoinTheta]
  have hDegreeW : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [hTotalDegLe, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]
  have hMin2 : Derivations2.IsMinimalForEvaluation c X.T ϑ W := by
    intro p hp hpVanish k
    have hLabelBound : p.map (evaluationHom2 c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, eval_params_and_vars_mem_adjoin c X.T _⟩, rfl⟩
    obtain ⟨hPlaceLPos, hpL⟩ := (Polynomial.mem_lifts _).1 hLabelBound
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : hPlaceLPos = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have hEvalAux21 : Polynomial.aeval ϑ hPlaceLPos = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← eval_at_root_eq_eval_map, hpVanish]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 hEvalAux21
      have h1 : hPlaceLPos.degree ≤ p.degree := by
        rw [← Polynomial.degree_map hPlaceLPos (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq hDegreeW)))
  have hDerivNe20 : evalCoeffPoly c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro hDerivNe20
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero hWMonic3 h, eval_at_root_eq_eval_map,
          Polynomial.map_one, Polynomial.eval_one] at hRoot5
        exact one_ne_zero hRoot5
      · exact h
    have h := hMin2 _ (Polynomial.degree_derivative_lt hWMonic3.ne_zero) hDerivNe20 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, hWMonic3.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have hThetaSize : AlgOfSize2 (G^[7] g) y ϑ := by
    have hb : AlgOfSize2 (G^[6] g) y (aeval v q₀) :=
      algOfSize_aeval hResult2 E v (fun i => algOfSize_mono18 (hgk 5) (hvAlgOfSize i)) (bounded_mono62 h₅ hq₀)
    rw [hComparisonStep]
    exact (hMAux8 E (G^[6] g) _ _ hb (algOfSize_mono18 (hStep17 (i := 1) g (by norm_num)) hTheta2)).2.1
  have hdBoundSeven : d ≤ G^[7] g := hdBound5.trans (hStep17 g (by norm_num))
  have hPowBound8 : ∀ j < d, AlgOfSize2 (G^[8] g) y (ϑ ^ j) := fun j hj =>
    algOfSize_pow hResult2 E hThetaSize (hj.le.trans hdBoundSeven)
  refine ⟨ϑ, W, algOfSize_mono18 (hle 7 (by norm_num) g) hThetaSize,
    univariateCoefficientBound_mono2 (hle 6 (by norm_num) g) hFrame, hWMonic3, hRoot5, hDerivNe20, hMin2, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => iterate_le_iterate_of_le12 hG le_rfl hg'
  have hgLeIterate : ∀ k, g' ≤ G^[k] g' := fun k => self_le_iterate4 hG k g'
  have hdBoundEight : d ≤ G^[8] g' := hdBoundSeven.trans ((hStep17 g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, hRepresentation6⟩ := hSpan4 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (hGradedFamily _ (hg'.trans (hgLeIterate 8)))
    ⟨by change Fintype.card τ ≤ _; have := hgLeIterate 8; omega, by rw [Fintype.card_fin]; exact hdBoundEight,
      fun j => algOfSize_mono18 (hgg 8) (hPowBound8 j j.2)⟩
    (algOfSize_mono18 (hgLeIterate 8) hx) (mem_span_powers_of_primitive hint htop hdeg.le x)
  have hquot : ∀ j, QuotOfSize2 (G^[10] g') v (e j) := fun j =>
    hQuot E (G^[9] g') _ v (e j) (hGradedFamily _ (hg'.trans (hgLeIterate 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', hqNe2, hNBound18⟩ := exists_bounded_common_denominator v e hquot
  have hdBoundTen : d ≤ G^[10] g' := hdBoundEight.trans (hStep17 g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (succ_mul_le_growth hG hdBoundTen).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    bounded_mono62 (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    univariateCoefficientBound_mono2 (hle 11 (by norm_num) g')
      (univariate_bound_sum N' (hdBoundTen.trans (hStep17 g' (by norm_num))) fun k => bounded_mono62 h₁₁ (hN' k)),
    hqNe2, ?_⟩
  rw [hRepresentation6, Finset.mul_sum]
  simp only [evalCoeffPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (hNBound18 k)

end ArithmeticCore.V.Vojta.Field
