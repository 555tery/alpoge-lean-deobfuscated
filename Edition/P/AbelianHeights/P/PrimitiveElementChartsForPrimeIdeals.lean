/- Reading edition
Builds primitive element charts for characteristic zero prime quotients by clearing
denominators and encoding univariate generator relations in an additional polynomial
variable.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {n : ℕ}

private def liftSubsetCoefficients (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def embedLastVariable (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (liftSubsetCoefficients S).toRingHom (X (Fin.last n))

private theorem embed_last_variable_monomial (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    embedLastVariable S (Polynomial.monomial k a) =
      liftSubsetCoefficients S a * X (Fin.last n) ^ k := by
  simp only [embedLastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def extractLastVariable (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem degreeOf_eq_zero_of_not_mem_vars {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hNonzero
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem vars_lift_subset_coefficients (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (liftSubsetCoefficients S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v hWitness
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a hWitness)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem embed_last_variable_mem_supported (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    embedLastVariable S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [embedLastVariable, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v hWitness => (vars_lift_subset_coefficients S _ v hWitness).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem degreeOf_embed_last_le_natDegree (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (embedLastVariable S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [embedLastVariable, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_eq_zero_of_not_mem_vars fun h =>
    (vars_lift_subset_coefficients S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem pderiv_embed_last_variable (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (embedLastVariable S p) =
      embedLastVariable S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (liftSubsetCoefficients S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (vars_lift_subset_coefficients S a _ h).1 rfl
    simp only [embedLastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem substitute_last_linear_form_last (lam : Fin n → ℤ) :
    substituteLastLinearForm lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [substituteLastLinearForm, aeval_X, Fin.lastCases_last]

private theorem substitute_last_linear_form_castSucc (lam : Fin n → ℤ) (i : Fin n) :
    substituteLastLinearForm lam (X i.castSucc) = X i := by
  rw [substituteLastLinearForm, aeval_X, Fin.lastCases_castSucc]

private theorem substitute_last_lift_coefficients (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    substituteLastLinearForm lam (liftSubsetCoefficients S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [liftSubsetCoefficients, substituteLastLinearForm]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, liftSubsetCoefficients, rename_X, rename_X,
      substitute_last_linear_form_castSucc]

private theorem substitute_last_embed_last_variable (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    substituteLastLinearForm lam (embedLastVariable S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [embedLastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substitute_last_lift_coefficients, substitute_last_linear_form_last]

private theorem extract_embed_last_variable (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    extractLastVariable n (embedLastVariable S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have hVanish : ∀ a : MvPolynomial S ℤ, extractLastVariable n (liftSubsetCoefficients S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [liftSubsetCoefficients, extractLastVariable]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [liftSubsetCoefficients, extractLastVariable]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [embed_last_variable_monomial, map_mul, map_pow, hVanish, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [extractLastVariable]

private theorem natDegree_extract_last_le_degreeOf (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (extractLastVariable n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : extractLastVariable n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [extractLastVariable, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem natDegree_le_degreeOf_embed_last (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (embedLastVariable S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (extractLastVariable n (embedLastVariable S p)).natDegree := by
        rw [extract_embed_last_variable]
    _ ≤ _ := natDegree_extract_last_le_degreeOf _

private theorem exists_embed_last_of_vars (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, embedLastVariable S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v hWitness => hf v hWitness
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, hWitness, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [embedLastVariable]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact hWitness u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [embedLastVariable, liftSubsetCoefficients]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [embedLastVariable, liftSubsetCoefficients]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem clear_denominator_of_mem_closure {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem exists_nonzero_relation_of_clear_den {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d hdNe3 hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdNe3 i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem exists_chart_of_generator_relations {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (hEvalZero58 : g.eval₂ ι w = 0)
    (hBelowFind : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (hBezout9 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : PrimitiveElementChart n, s.RectangleRepresentation P := by
  subst hι hw
  have hAux : ∀ p, ψ (substituteLastLinearForm lam (embedLastVariable S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [substitute_last_embed_last_variable, Polynomial.hom_eval₂]
  have hNonzero : ∀ a, a ≠ 0 → substituteLastLinearForm lam (liftSubsetCoefficients S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← substitute_last_lift_coefficients S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hExpandEq : liftSubsetCoefficients S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      embedLastVariable S g.eraseLead = embedLastVariable S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [embedLastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨PrimitiveElementChart.mk lam (Finset.univ \ S) g.natDegree (liftSubsetCoefficients S g.leadingCoeff)
    (embedLastVariable S g.eraseLead) (liftSubsetCoefficients S δ)
    (fun i => embedLastVariable S (h i)) (liftSubsetCoefficients S D) (embedLastVariable S U)
    (embedLastVariable S B), ?_⟩
  unfold PrimitiveElementChart.RectangleRepresentation PrimitiveElementChart.CoordDual PrimitiveElementChart.mainEquation
    PrimitiveElementChart.coordinateEquation PrimitiveElementChart.isBaseVariable PrimitiveElementChart.isBaseOrLastVariable
  dsimp only
  rw [hExpandEq]
  refine ⟨⟨hg, fun v hWitness => vars_lift_subset_coefficients S _ v hWitness,
    fun v hWitness => mem_supported.mp (embed_last_variable_mem_supported S _) hWitness, ?_,
    fun v hWitness => vars_lift_subset_coefficients S _ v hWitness,
    fun x _ v hWitness => mem_supported.mp (embed_last_variable_mem_supported S _) hWitness,
    fun v hWitness => vars_lift_subset_coefficients S _ v hWitness, ?_⟩, ?_, ?_,
    hNonzero _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), hNonzero _ hδ, hNonzero _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (degreeOf_embed_last_le_natDegree S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [pderiv_embed_last_variable, ← map_mul, ← map_mul, ← map_add, hBezout9]
    simp only [embedLastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [hAux]; exact hEvalZero58)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, substitute_last_linear_form_castSucc, map_sub, map_mul, hAux,
      substitute_last_lift_coefficients, ← hh x]
    simp
  · intro f hf hdeg hmem
    obtain ⟨r, rfl⟩ := exists_embed_last_of_vars S f hf
    have hr : r.natDegree < g.natDegree :=
      (natDegree_le_degreeOf_embed_last S r).trans_lt hdeg
    rw [hBelowFind r (by rw [← hAux]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem exists_chart_of_charZero_kernel {L : Type} [Field L] [CharZero L]
    (hPrimitive4 : IntegralLinearPrimitiveElement) (hGenPoly : AlgebraicGeneratorPolynomialData)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : PrimitiveElementChart n, s.RectangleRepresentation P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have hPsiImage : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := hPrimitive4 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with iota3
  have hIotaInj : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, hPsiImage, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with hwDef
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have hAlg5 : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, hAux3⟩ := halg
    obtain ⟨q, hqPos2, hqw⟩ := exists_nonzero_relation_of_clear_den ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hAux3)
      fun i => clear_denominator_of_mem_closure ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, hqPos2, by rw [Polynomial.aeval_def]; exact hqw⟩
  have hRangeAux : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, hEvalZero58, hRoot4, δ, h, hδ, hh, D, U, B, hD, hBezout9⟩ :=
    hGenPoly (MvPolynomial S ℤ) L hIotaInj w hAlg5 n x hRangeAux
  rw [Polynomial.aeval_def] at hEvalZero58
  refine exists_chart_of_generator_relations P ψ hψ S lam ι rfl hIotaInj w hw g hg hEvalZero58
    (fun r hr hd => hRoot4 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD hBezout9
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem prime_chart_from_generator_data : PrimeChartFromGeneratorData := by
  intro hPrimitive4 hGenPoly n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact exists_chart_of_charZero_kernel hPrimitive4 hGenPoly P ψ hψ

end ArithmeticCore.AbelianHeights2
