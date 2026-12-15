/- Reading edition
Iterates polynomial pseudodivision in zeroth Witt coordinates to bound the remainder
weight and reduce each selected exponent below the corresponding relation degree.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K]

private def zeroCoordIdx8 (i : ι) : CoordIndex fun _ : ι => 2 := ⟨(i, 0), Nat.two_pos⟩

private theorem zeroCoord_injective : Function.Injective (zeroCoordIdx8 (ι := ι)) := fun i j h => by
  simpa [zeroCoordIdx8] using congrArg (fun v : CoordIndex fun _ : ι => 2 => v.1.1) h

variable (K) in
private def zeroCoordEval {σ : Type} (f : σ → ι) : MvPolynomial σ ℤ →+* CoordPolynomial K fun _ : ι => 2 :=
  (aeval fun s => (X (zeroCoordIdx8 (f s)) : CoordPolynomial K fun _ : ι => 2)).toRingHom

private theorem indexWeight_single_zeroCoord2 (i : ι) (k : ℕ) :
    indexWeight p 1 (Finsupp.single (zeroCoordIdx8 i) k) = k / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single]
  simp only [coordWeight, zeroCoordIdx8, Pi.one_apply, one_mul, nsmul_eq_mul, zero_add, pow_one]
  field_simp

private theorem index_weight_map_zero_coord_eq_degree_div {σ : Type} (f : σ → ι) (n : σ →₀ ℕ) :
    indexWeight p 1 (n.mapDomain fun s => zeroCoordIdx8 (f s)) = n.degree / p := by
  induction n using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add n n' hn hn' => rw [Finsupp.mapDomain_add, multiIndexWeight_add, hn, hn', map_add]; push_cast; ring
  | single s k => rw [Finsupp.mapDomain_single, indexWeight_single_zeroCoord2, Finsupp.degree_single]

omit [Fact p.Prime] in
private theorem zeroCoordEval_eq_rename_map {σ : Type} (f : σ → ι) (c : MvPolynomial σ ℤ) :
    zeroCoordEval K f c = rename (fun s => zeroCoordIdx8 (f s)) (map (Int.castRingHom K) c) := by
  induction c using MvPolynomial.induction_on with
  | C n => simp [zeroCoordEval]
  | add c c' hc hc' => rw [map_add, hc, hc', map_add, map_add]
  | mul_X c s hc => rw [map_mul, map_mul, map_mul, hc]; simp [zeroCoordEval]

private theorem zeroCoordEval_mem_weightAtMost {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (c : MvPolynomial σ ℤ) : zeroCoordEval K f c ∈ weightAtMost p _ K 1 (c.totalDegree / p) := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [zeroCoordEval_eq_rename_map, support_rename_of_injective (f := fun s => zeroCoordIdx8 (f s))
    (zeroCoord_injective.comp hf)] at ha
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha
  rw [index_weight_map_zero_coord_eq_degree_div]
  gcongr
  exact_mod_cast le_totalDegree (support_map_subset _ _ hn)

private theorem coeff_zero_eq_zeroCoordEval (f : MvPolynomial ι ℤ) :
    (wittEvalPoly p K f).coeff 0 = zeroCoordEval K id f := by
  have h := DFunLike.congr_fun
    (comp_aeval (R := ℤ) (wittVariables p (fun _ : ι => 2) K)
      (WittVector.constantCoeff (p := p)).toIntAlgHom) f
  refine (WittVector.constantCoeff_apply _).symm.trans (h.trans ?_)
  simp [zeroCoordEval, wittVariables, zeroCoordIdx8, WittVector.constantCoeff_apply]
  rfl

private theorem relation_coeff_zero_eq_eval (𝒟 : AlgebraicPresentation ι) (l : {l // l ∉ 𝒟.T}) :
    (wittEvalPoly p K (𝒟.rel l)).coeff 0 =
      (𝒟.ν l).eval₂ (zeroCoordEval K Subtype.val) (X (zeroCoordIdx8 l.1)) := by
  rw [coeff_zero_eq_zeroCoordEval, AlgebraicPresentation.rel, evalNested, Polynomial.hom_eval₂]
  congr 1
  · exact MvPolynomial.ringHom_ext (fun n => by simp [zeroCoordEval]) fun i => by simp [zeroCoordEval]
  · simp [zeroCoordEval]

private theorem lead_frobenius_pow_eq_prod [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ) :
    wittEvalZeroPow p K 𝒟.lead ^ g = ∏ l, zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) := by
  rw [wittEvalZeroPow, coeff_zero_eq_zeroCoordEval, AlgebraicPresentation.lead, map_prod, ← pow_mul, ← Finset.prod_pow,
    mul_comm p g]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [zeroCoordEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rfl

private theorem monomial_mul_eval_mem_restrictSupport {σ : Type} {f : σ → ι} (hf : Function.Injective f)
    (u : ι) (m : WittMultiIndex fun _ : ι => 2) (ν : Polynomial (MvPolynomial σ ℤ)) :
    monomial m (1 : K) * ν.eval₂ (zeroCoordEval K f) (X (zeroCoordIdx8 u)) ∈ restrictSupport K
      {a | ∃ i, ∃ n ∈ (ν.coeff i).support,
        a = m + n.mapDomain (fun s => zeroCoordIdx8 (f s)) + Finsupp.single (zeroCoordIdx8 u) i} := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_restrictSupport_iff]
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
  rw [zeroCoordEval_eq_rename_map, support_rename_of_injective (f := fun s => zeroCoordIdx8 (f s))
    (zeroCoord_injective.comp hf)] at hc₁
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc₁
  rw [X_pow_eq_monomial] at hc₂
  rw [Finset.mem_singleton.1 (support_monomial_subset hb),
    Finset.mem_singleton.1 (support_monomial_subset hc₂)]
  exact ⟨i, n, support_map_subset _ _ hn, by rw [add_assoc]⟩

private theorem replacement_indexWeight_le {σ : Type} (f : σ → ι) (u : ι) (m : WittMultiIndex fun _ : ι => 2)
    (n : σ →₀ ℕ) (i : ℕ) {D : ℝ} {b : ℕ} (hm : indexWeight p 1 m ≤ D) (hn : n.degree + i ≤ b * p) :
    indexWeight p 1 (m.erase (zeroCoordIdx8 u) + n.mapDomain (fun s => zeroCoordIdx8 (f s)) +
      Finsupp.single (zeroCoordIdx8 u) i) ≤ D + b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hsplit := congrArg (indexWeight p 1) (Finsupp.single_add_erase (zeroCoordIdx8 u) m)
  rw [multiIndexWeight_add, indexWeight_single_zeroCoord2] at hsplit
  have hk : (0 : ℝ) ≤ m (zeroCoordIdx8 u) / p := by positivity
  have hn' : ((n.degree : ℝ) + i) / p ≤ b := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hn
  rw [multiIndexWeight_add, multiIndexWeight_add, index_weight_map_zero_coord_eq_degree_div, indexWeight_single_zeroCoord2, add_assoc, ← add_div]
  linarith

private def replace {σ : Type} (f : σ → ι) (u : ι) (B : CoordPolynomial K fun _ : ι => 2)
    (P : ℕ → Polynomial (MvPolynomial σ ℤ)) : CoordPolynomial K fun _ : ι => 2 :=
  ∑ m ∈ B.support, B.coeff m • (monomial (m.erase (zeroCoordIdx8 u)) (1 : K) *
    (P (m (zeroCoordIdx8 u))).eval₂ (zeroCoordEval K f) (X (zeroCoordIdx8 u)))

private theorem replace_mem_restrictSupport {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    (B : CoordPolynomial K fun _ : ι => 2) (P : ℕ → Polynomial (MvPolynomial σ ℤ)) :
    replace f u B P ∈ restrictSupport K {a | ∃ m ∈ B.support, ∃ i,
      ∃ n ∈ ((P (m (zeroCoordIdx8 u))).coeff i).support, a = m.erase (zeroCoordIdx8 u) +
        n.mapDomain (fun s => zeroCoordIdx8 (f s)) + Finsupp.single (zeroCoordIdx8 u) i} :=
  Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (restrictSupport_mono K
    (by rintro _ ⟨i, n, hn, ha⟩; exact ⟨m, hm, i, n, hn, ha⟩) (monomial_mul_eval_mem_restrictSupport hf u _ _))

private theorem replace_mem_weightAtMost {σ : Type} {f : σ → ι} (hf : Function.Injective f) (u : ι)
    {B : CoordPolynomial K fun _ : ι => 2} {P : ℕ → Polynomial (MvPolynomial σ ℤ)} {D : ℝ} {b : ℕ}
    (hB : B ∈ weightAtMost p _ K 1 D) (hP : ∀ m ∈ B.support, ∀ i,
      ∀ n ∈ ((P (m (zeroCoordIdx8 u))).coeff i).support, n.degree + i ≤ b * p) :
    replace f u B P ∈ weightAtMost p _ K 1 (D + b) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_mem_restrictSupport hf u B P) ha
  exact replacement_indexWeight_le f u m n i (mem_weightAtMost_iff.1 hB m hm) (hP m hm i n hn)

private theorem weight_at_most_mono21 {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => 2) K 1 γ ≤ weightAtMost p _ K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem mul_weight_at_most_mono {H : Submodule K (CoordPolynomial K fun _ : ι => 2)} {γ γ' : ℝ} (h : γ ≤ γ') :
    H * weightAtMost p _ K 1 γ ≤ H * weightAtMost p _ K 1 γ' :=
  mul_le_mul' le_rfl (weight_at_most_mono21 h)

private theorem mul_mem_mul_weight_at_most3 {H : Submodule K (CoordPolynomial K fun _ : ι => 2)} {x y : CoordPolynomial K fun _ : ι => 2}
    {γ γ' : ℝ} (hx : x ∈ H * weightAtMost p _ K 1 γ) (hy : y ∈ weightAtMost p _ K 1 γ') :
    x * y ∈ H * weightAtMost p _ K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun h hh d hd => ?_) fun u u' hu hu' => ?_
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hh (mul_mem_weightAtMost hd hy)
  · rw [add_mul]
    exact add_mem hu hu'

private theorem exists_weighted_pseudodivision (hPowBound8 : pseudoDivisionBound) {σ : Type} {f : σ → ι}
    (hf : Function.Injective f) (u : ι) (hu : ∀ s, f s ≠ u) {g : ℕ}
    {ν : Polynomial (MvPolynomial σ ℤ)} (hν : UnivariateCoefficientBound g ν) (hN : 0 < ν.natDegree) {D : ℝ}
    {B : CoordPolynomial K fun _ : ι => 2} (hB : B ∈ weightAtMost p _ K 1 D)
    (he : ∀ m ∈ B.support, m (zeroCoordIdx8 u) ≤ g * p) :
    ∃ Q R : CoordPolynomial K fun _ : ι => 2, zeroCoordEval K f ν.leadingCoeff ^ (g * p) * B =
      Q * ν.eval₂ (zeroCoordEval K f) (X (zeroCoordIdx8 u)) + R ∧ Q ∈ weightAtMost p _ K 1 (D + (g * (g + 2) : ℕ)) ∧
      R ∈ weightAtMost p _ K 1 (D + (g * (g + 2) : ℕ)) ∧ ∀ a ∈ R.support, a (zeroCoordIdx8 u) < ν.natDegree ∧
        ∃ m ∈ B.support, ∀ w, w ≠ u → (∀ s, f s ≠ w) → a (zeroCoordIdx8 w) = m (zeroCoordIdx8 w) := by
  classical
  have hDivEq2 : ∀ j, ∃ q r : Polynomial (MvPolynomial σ ℤ), j ≤ g * p →
      Polynomial.C ν.leadingCoeff ^ (g * p) * Polynomial.X ^ j = q * ν + r ∧
        r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
        ∀ k, Bounded2 (g * p * (g + 1)) (q.coeff k) ∧ Bounded2 (g * p * (g + 1)) (r.coeff k) := by
    intro j
    by_cases hj : j ≤ g * p
    · obtain ⟨q, r, h₁, h₂, h₃, h₄, -⟩ := hPowBound8 σ g (g * p) j ν hν hN hj
      exact ⟨q, r, fun _ => ⟨h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose q r hqr using hDivEq2
  have hgp : g ≤ g * p := Nat.le_mul_of_pos_right g (Fact.out : p.Prime).pos
  have hsize : g * p * (g + 1) + g * p = g * (g + 2) * p := by ring
  have hNonzero : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      i ≤ P.natDegree := fun P i n hn =>
    Polynomial.le_natDegree_of_ne_zero fun h0 => by simp [h0] at hn
  have hCoeffBound : ∀ (P : Polynomial (MvPolynomial σ ℤ)) i n, n ∈ (P.coeff i).support →
      Bounded2 (g * p * (g + 1)) (P.coeff i) → n.degree ≤ g * p * (g + 1) := fun P i n hn hb =>
    (le_totalDegree hn).trans hb.1
  refine ⟨replace f u B q, replace f u B r, ?_, replace_mem_weightAtMost hf u hB fun m hm i n hn => ?_,
    replace_mem_weightAtMost hf u hB fun m hm i n hn => ?_, fun a ha => ?_⟩
  · conv_lhs => rw [as_sum B]
    rw [replace, replace, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : monomial m (B.coeff m) = C (B.coeff m) * monomial
        (m.erase (zeroCoordIdx8 u) + Finsupp.single (zeroCoordIdx8 u) (m (zeroCoordIdx8 u))) 1 := by
      rw [C_mul_monomial, mul_one, add_comm, Finsupp.single_add_erase]
    have key := congrArg (Polynomial.eval₂ (zeroCoordEval K f) (X (zeroCoordIdx8 u))) (hqr _ (he m hm)).1
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at key
    rw [hm', monomial_add_single, smul_eq_C_mul, smul_eq_C_mul]
    linear_combination (C (B.coeff m) * monomial (m.erase (zeroCoordIdx8 u)) (1 : K)) * key
  · have h₁ := hCoeffBound _ i n hn ((hqr _ (he m hm)).2.2.2 i).1
    have h₂ := (hNonzero _ i n hn).trans (hqr _ (he m hm)).2.2.1
    linarith [he m hm]
  · have h₁ := hCoeffBound _ i n hn ((hqr _ (he m hm)).2.2.2 i).2
    have h₂ := (hNonzero _ i n hn).trans_lt (hqr _ (he m hm)).2.1
    linarith [hν.1]
  · obtain ⟨m, hm, i, n, hn, rfl⟩ := (mem_restrictSupport_iff K).1 (replace_mem_restrictSupport hf u B r) ha
    have hrange : ∀ w, (∀ s, f s ≠ w) → zeroCoordIdx8 w ∉ Set.range fun s => zeroCoordIdx8 (f s) :=
      fun w hw ⟨s, hs⟩ => hw s (zeroCoord_injective hs)
    refine ⟨?_, m, hm, fun w hw hwf => ?_⟩
    · have hi := (hNonzero _ i n hn).trans_lt (hqr _ (he m hm)).2.1
      simpa [Finsupp.mapDomain_of_notMem_range _ _ (hrange u hu)] using hi
    · have hvw : zeroCoordIdx8 u ≠ zeroCoordIdx8 w := fun h => hw (zeroCoord_injective h).symm
      simp [Finsupp.erase_ne hvw.symm, Finsupp.mapDomain_of_notMem_range _ _ (hrange w hwf), hvw]

private theorem exists_bounded_remainder_mod_zero_coeffs [Fintype ι] [DecidableEq ι] (hPowBound8 : pseudoDivisionBound) (𝒟 : AlgebraicPresentation ι)
    {g : ℕ} (hDegBound38 : 𝒟.Bounds19 g) {A : CoordPolynomial K fun _ : ι => 2} (hA : A ∈ weightAtMost p _ K 1 g)
    (s : Finset {l // l ∉ 𝒟.T}) : ∃ r : CoordPolynomial K fun _ : ι => 2,
      r ∈ weightAtMost p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) ∧
      (∀ a ∈ r.support, ∀ l, (l ∈ s → a (zeroCoordIdx8 l.1) < (𝒟.ν l).natDegree) ∧
        (l ∉ s → a (zeroCoordIdx8 l.1) ≤ g * p)) ∧
      (∏ l ∈ s, zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r ∈
        Submodule.span K (Set.range fun l => (wittEvalPoly p K (𝒟.rel l)).coeff 0) *
          weightAtMost p _ K 1 (g + s.card * (g * (g + 2)) : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A, by simpa using hA, fun a ha l => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ?_⟩, by simp⟩
    have hsplit := congrArg (indexWeight p 1) (Finsupp.single_add_erase (zeroCoordIdx8 l.1) a)
    rw [multiIndexWeight_add, indexWeight_single_zeroCoord2] at hsplit
    have h₀ := indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one)
      (a.erase (zeroCoordIdx8 l.1))
    have hle : (a (zeroCoordIdx8 l.1) : ℝ) / p ≤ g := by linarith [mem_weightAtMost_iff.1 hA a ha]
    rw [div_le_iff₀ hp] at hle
    exact_mod_cast hle
  | insert l s hl ih =>
    obtain ⟨r, hr, hrSpec7, hmem⟩ := ih
    have hT : ∀ (w : {l // l ∉ 𝒟.T}) (t : 𝒟.T), (t : ι) ≠ w := fun w t h => w.2 (h ▸ t.2)
    obtain ⟨Q, R, hQR, hQ, hR, hRs⟩ := exists_weighted_pseudodivision hPowBound8 Subtype.val_injective l.1 (hT l)
      (hDegBound38.bounded l) (hDegBound38.pos l) hr fun m hm => (hrSpec7 m hm l).2 hl
    have hbound : ((g + s.card * (g * (g + 2)) : ℕ) : ℝ) + (g * (g + 2) : ℕ) =
        (g + (insert l s).card * (g * (g + 2)) : ℕ) := by
      rw [Finset.card_insert_of_notMem hl]
      push_cast
      ring
    refine ⟨R, hbound ▸ hR, fun a ha l' => ?_, ?_⟩
    · obtain ⟨hlt, m, hm, hmw⟩ := hRs a ha
      by_cases h : l' = l
      · subst h
        exact ⟨fun _ => hlt, fun h' => absurd (Finset.mem_insert_self _ _) h'⟩
      · rw [hmw l'.1 (fun h' => h (Subtype.ext h')) (hT l'), Finset.mem_insert]
        simpa [h] using hrSpec7 m hm l'
    · have hρ : (𝒟.ν l).eval₂ (zeroCoordEval K Subtype.val) (X (zeroCoordIdx8 l.1)) ∈
          Submodule.span K (Set.range fun l => (wittEvalPoly p K (𝒟.rel l)).coeff 0) :=
        Submodule.subset_span ⟨l, relation_coeff_zero_eq_eval 𝒟 l⟩
      have hlc : zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) ∈
          weightAtMost p _ K 1 (g * (g + 2) : ℕ) := by
        refine weight_at_most_mono21 ?_ (pow_mem_weight_le (zeroCoordEval_mem_weightAtMost Subtype.val_injective _) _)
        have hd : ((𝒟.ν l).leadingCoeff.totalDegree : ℝ) ≤ g :=
          by exact_mod_cast ((hDegBound38.bounded l).2 _).1
        have hgp := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ g * p)
        rw [mul_div_assoc', div_le_iff₀ hp]
        push_cast
        nlinarith
      rw [Finset.prod_insert hl, ← hbound]
      rw [show zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) *
          (∏ l ∈ s, zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - R =
          ((∏ l ∈ s, zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p)) * A - r) *
            zeroCoordEval K Subtype.val (𝒟.ν l).leadingCoeff ^ (g * p) +
          (𝒟.ν l).eval₂ (zeroCoordEval K Subtype.val) (X (zeroCoordIdx8 l.1)) * Q by linear_combination hQR]
      exact add_mem (mul_mem_mul_weight_at_most3 hmem hlc)
        (mul_weight_at_most_mono (by simp) (Submodule.mul_mem_mul hρ hQ))

private theorem cubic_remainder_bound_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * (g * (g + 2)) ≤ G' g := by
  have hGrowthLe3 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.1.2 b)
  have hLeIterate : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (hGrowthLe3 b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  have hPowBound8 : g + g * (g * (g + 2)) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · calc g + g * (g * (g + 2)) ≤ (g + 2) ^ 3 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc g + g * (g * (g + 2)) ≤ G g := hPowBound8.trans (hG.1.2 g)
    _ ≤ G^[98] (G g) := hLeIterate 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem weighted_zero_coord_reduction : remainderReductionStep := by
  classical
  intro _ hPowBound8 G G' hG _ ι _ _ 𝒟 g hDegBound38 p _ K _ _ A hA
  obtain ⟨r, hr, hrSpec7, hmem⟩ := exists_bounded_remainder_mod_zero_coeffs hPowBound8 𝒟 hDegBound38 hA Finset.univ
  refine ⟨r, fun l => (degreeOf_lt_iff (hDegBound38.pos l)).2 fun a ha =>
    (hrSpec7 a ha l).1 (Finset.mem_univ _), ?_⟩
  rw [lead_frobenius_pow_eq_prod]
  refine mul_weight_at_most_mono ?_ hmem
  have hcard : (Finset.univ : Finset {l // l ∉ 𝒟.T}).card ≤ g :=
    (Fintype.card_subtype_le _).trans hDegBound38.card_le
  have := (Nat.add_le_add_left (Nat.mul_le_mul_right (g * (g + 2)) hcard) g).trans (cubic_remainder_bound_le_lift hG g)
  exact_mod_cast this

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
