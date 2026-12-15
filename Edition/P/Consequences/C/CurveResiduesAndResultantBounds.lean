/- Reading edition
Shows that polynomial evaluation commutes with taking residues, bounds exceptional places,
and uses resultants to construct polynomial multiples of nonzero curve evaluations.
-/

module
public import P.Consequences.P.PolynomialRootAndEvaluationHeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def chartEvalToValuationRing {t y : K} {O : points2 F K} (htMemO : t ∈ O.1) (hY5 : y ∈ O.1) :
    F[X][X] →+* O.1 :=
  eval₂RingHom (eval₂RingHom ((algebraMap F K).codRestrict O.1 fun c => O.2.1 c) ⟨t, htMemO⟩) ⟨y, hY5⟩

omit [NumberField F] in
lemma coe_chart_eval_to_valuation_ring {t y : K} {O : points2 F K} (htMemO : t ∈ O.1) (hY5 : y ∈ O.1)
    (A : F[X][X]) : ((chartEvalToValuationRing htMemO hY5 A : O.1) : K) = evalBivariate5 t y A := by
  have key : (SubringClass.subtype O.1).comp (chartEvalToValuationRing htMemO hY5) =
      eval₂RingHom (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    ext <;> simp [chartEvalToValuationRing]
  exact congr($key A)

lemma chart_eval_mem_and_value (hV : PlaceResidueProperties) {t y : K} {O : points2 F K} (htMemO : t ∈ O.1)
    (hY5 : y ∈ O.1) (A : F[X][X]) :
    evalBivariate5 t y A ∈ O.1 ∧ residueValue O (evalBivariate5 t y A) = A.evalEval (residueValue O t) (residueValue O y) := by
  have hmem : evalBivariate5 t y A ∈ O.1 := by
    rw [← coe_chart_eval_to_valuation_ring htMemO hY5 A]; exact (chartEvalToValuationRing htMemO hY5 A).2
  refine ⟨hmem, ?_⟩
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have key : φ.comp (chartEvalToValuationRing htMemO hY5) = evalEvalRingHom (residueValue O t) (residueValue O y) := by
    ext c <;> simp [chartEvalToValuationRing, hφ, hc]
  have := congr($key A)
  simp only [RingHom.comp_apply, hφ, coe_chart_eval_to_valuation_ring] at this
  exact this

lemma inv_mem_and_point_eval_inv (hV : PlaceResidueProperties) {O : points2 F K} {f : K} (hf : f ∈ O.1)
    (h : residueValue O f ≠ 0) : f⁻¹ ∈ O.1 ∧ residueValue O f⁻¹ = (residueValue O f)⁻¹ := by
  obtain ⟨φ, hφ, -, hinv⟩ := (hV F K).1 O
  have hi : f⁻¹ ∈ O.1 := hinv f h
  refine ⟨hi, ?_⟩
  have hfNe : f ≠ 0 := by
    rintro rfl
    apply h
    have := hφ ⟨0, O.1.zero_mem⟩
    rw [← this]
    exact map_zero φ
  have hmul : φ ⟨f, hf⟩ * φ ⟨f⁻¹, hi⟩ = 1 := by
    rw [← map_mul, ← map_one φ]
    congr 1
    ext
    simp [hfNe]
  rw [hφ, hφ] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma inv_mem_and_value_zero_of_not_mem (hV : PlaceResidueProperties) {O : points2 F K} {f : K} (hf : f ∉ O.1) :
    f⁻¹ ∈ O.1 ∧ residueValue O f⁻¹ = 0 := by
  have hi : f⁻¹ ∈ O.1 := (O.1.mem_or_inv_mem f).resolve_left hf
  refine ⟨hi, ?_⟩
  by_contra h
  obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
  exact hf (by simpa using hinv f⁻¹ h)

lemma aeval_mem_and_value (hV : PlaceResidueProperties) {t : K} {O : points2 F K} (htMemO : t ∈ O.1)
    (q : F[X]) : aeval t q ∈ O.1 ∧ residueValue O (aeval t q) = q.eval (residueValue O t) := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hmem : ∀ q : F[X], aeval t q ∈ O.1 := fun q => by
    induction q using Polynomial.induction_on with
    | C c => simpa using O.2.1 c
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n c _ =>
      simpa using mul_mem (O.2.1 c) (pow_mem htMemO (n + 1))
  refine ⟨hmem q, ?_⟩
  have key : ∀ q : F[X], φ ⟨aeval t q, hmem q⟩ = q.eval (residueValue O t) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => simpa [hφ] using hc c
    | add p q hp hq =>
      have : (⟨aeval t (p + q), hmem (p + q)⟩ : O.1) =
          ⟨aeval t p, hmem p⟩ + ⟨aeval t q, hmem q⟩ := by
        ext; simp
      rw [this, map_add, hp, hq, eval_add]
    | monomial n c _ =>
      have : (⟨aeval t (C c * X ^ (n + 1)), hmem _⟩ : O.1) =
          ⟨algebraMap F K c, O.2.1 c⟩ * (⟨t, htMemO⟩ ^ (n + 1)) := by
        ext; simp
      rw [this, map_mul, map_pow, hφ, hφ, hc]
      simp
  rw [← key q, hφ]

lemma encard_poly_value_zeros_le (hV : PlaceResidueProperties) {t : K} (hStepError : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {q : F[X]} (hq : q ≠ 0) :
    {O : points2 F K | q.eval (residueValue O t) = 0}.encard ≤ (q.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) := by
  classical
  have hsub : {O : points2 F K | q.eval (residueValue O t) = 0} ⊆
      ⋃ c ∈ q.roots.toFinset, {O : points2 F K | residueValue O t = c} := by
    intro O hO
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
    exact ⟨residueValue O t, (mem_roots hq).2 hO, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun c _ => (hV F K).2 t hStepError hfin c).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (q.roots.toFinset.card : ℕ) ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' q)
  push_cast
  gcongr

lemma encard_parameter_poles_le (hV : PlaceResidueProperties) {t : K} (hStepError : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) : {O : points2 F K | t ∉ O.1}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := by
  have e : F⟮t⁻¹⟯ = F⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self F t)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self F t⁻¹)
  have hTInvTrans : Transcendental F t⁻¹ := fun h => hStepError (IsAlgebraic.inv_iff.mp h)
  have hFinDim : FiniteDimensional F⟮t⁻¹⟯ K := by rw [e]; exact hfin
  have hc := (hV F K).2 t⁻¹ hTInvTrans hFinDim 0
  rw [e] at hc
  refine (Set.encard_le_encard fun O hO => ?_).trans hc
  exact (inv_mem_and_value_zero_of_not_mem hV hO).2

omit [NumberField F] in
lemma importedIsModel.finite_dimensional_and_finrank_eq_degree {P : F[X][X]} {t y : K} (hM : importedIsModel P t y) :
    FiniteDimensional F⟮t⟯ K ∧ finrank F⟮t⟯ K = P.natDegree :=
  ⟨Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos), hM.natDegree_eq.symm⟩

lemma y_mem_of_leading_coeff_ne_zero (hV : PlaceResidueProperties) {P : F[X][X]} {t y : K} (hM : importedIsModel P t y)
    {O : points2 F K} (htMemO : t ∈ O.1) (hlc : P.leadingCoeff.eval (residueValue O t) ≠ 0) : y ∈ O.1 := by
  by_contra hy
  obtain ⟨hz, hYInvZero⟩ := inv_mem_and_value_zero_of_not_mem hV hy
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have hy0 : y ≠ 0 := fun h => hy (h ▸ O.1.zero_mem)
  set n := P.natDegree
  have hRoot5 := hM.root
  rw [eval₂_eq_sum_range] at hRoot5
  have hsum : ∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y⁻¹ ^ (n - i) = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y⁻¹ ^ (n - i) =
        (∑ i ∈ Finset.range (n + 1), aeval t (P.coeff i) * y ^ i) * y⁻¹ ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hBounds2 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      congr 1
      rw [show n = (n - i) + i by omega, pow_add, inv_pow, inv_pow, inv_pow]
      field_simp
      rw [show n - i + i - i = n - i by omega]
    rw [this]
    simpa using Or.inl hRoot5
  have hmem : ∀ i, aeval t (P.coeff i) ∈ O.1 := fun i => (aeval_mem_and_value hV htMemO _).1
  let s : O.1 := ∑ i ∈ Finset.range (n + 1), ⟨aeval t (P.coeff i), hmem i⟩ * ⟨y⁻¹, hz⟩ ^ (n - i)
  have hs0 : s = 0 := by
    ext
    simpa [s] using hsum
  have hPhiYInv : φ ⟨y⁻¹, hz⟩ = 0 := by rw [hφ]; exact hYInvZero
  have hPhiS : φ s = P.leadingCoeff.eval (residueValue O t) := by
    simp only [s]
    rw [map_sum, Finset.sum_eq_single n]
    · rw [map_mul, map_pow, hφ, Nat.sub_self, pow_zero, mul_one]
      exact (aeval_mem_and_value hV htMemO _).2
    · intro i hi hBounds2
      have : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hBounds2
      rw [map_mul, map_pow, hPhiYInv, zero_pow (by omega : n - i ≠ 0), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  rw [hs0, map_zero] at hPhiS
  exact hlc hPhiS.symm

omit [NumberField F] in
lemma det_nat_degree_le2 {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {d : ℕ}
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

omit [NumberField F] in
lemma nat_degree_sylvester_entry_le {P A : F[X][X]} {d : ℕ} (hP : DegreeLe2 P d)
    (hA : DegreeLe2 A d) (m n : ℕ) (i j : Fin (m + n)) :
    (P.sylvester A m n i j).natDegree ≤ d := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hA.2 _
    · simp
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hP.2 _
    · simp

omit [NumberField F] in
lemma resultant_ne_zero_of_eval_ne_zero {P A : F[X][X]} {t y : K} (hM : importedIsModel P t y)
    (hNonneg : evalBivariate5 t y A ≠ 0) : P.resultant A ≠ 0 := by
  classical
  let s : F⟮t⟯ := IntermediateField.AdjoinSimple.gen F t
  let ψ : F[X] →+* F⟮t⟯ := (aeval s).toRingHom
  have h1 : ∀ r : F[X], algebraMap F⟮t⟯ K (ψ r) = aeval t r := fun r => by
    simp [ψ, s]
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun r => h1 r
  have hψ : Function.Injective ψ := by
    intro p q hpq
    have : aeval t p = aeval t q := by rw [← h1, ← h1, hpq]
    exact (transcendental_iff_injective.mp hM.transcendental) this
  have homogeneousEvaluation : ∀ B : F[X][X], aeval y (B.map ψ) = evalBivariate5 t y B := fun B => by
    rw [aeval_def, eval₂_map, hcomp]
    rfl
  have hpos : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hMinpolyDeg : (minpoly F⟮t⟯ y).natDegree = (P.map ψ).natDegree := by
    rw [natDegree_map_eq_of_injective hψ, hM.natDegree_eq, ← IntermediateField.adjoin.finrank hint,
      htop, IntermediateField.finrank_top']
  have hRoot5 : aeval y (P.map ψ) = 0 := by rw [homogeneousEvaluation]; exact hM.root
  obtain ⟨u, hu⟩ := minpoly.dvd F⟮t⟯ y hRoot5
  have hP0 : P.map ψ ≠ 0 := by
    intro h0
    have := hM.natDegree_pos
    rw [← natDegree_map_eq_of_injective hψ, h0, natDegree_zero] at this
    exact lt_irrefl 0 this
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hP0 hu
  have hm0 : minpoly F⟮t⟯ y ≠ 0 := minpoly.ne_zero hint
  have hUDegZero : u.natDegree = 0 := by
    have := congrArg natDegree hu
    rw [natDegree_mul hm0 hu0, ← hMinpolyDeg] at this
    omega
  have hcu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hUDegZero
  have hc0 : u.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hcu; exact hu0 hcu
  have hMinpolyCoprime : IsCoprime (minpoly F⟮t⟯ y) (A.map ψ) := by
    rw [(minpoly.irreducible hint).coprime_iff_not_dvd]
    rintro ⟨w, hw⟩
    apply hNonneg
    rw [← homogeneousEvaluation, hw, map_mul, minpoly.aeval, zero_mul]
  have hUCoprime : IsCoprime u (A.map ψ) := by
    rw [hcu]
    exact isCoprime_one_left.of_isCoprime_of_dvd_left (isUnit_C.mpr hc0.isUnit).dvd
  have hcop : IsCoprime (P.map ψ) (A.map ψ) := by
    rw [hu]; exact hMinpolyCoprime.mul_left hUCoprime
  have hres := resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ, resultant_map_map] at hres
  intro h0
  exact hres (by rw [h0, map_zero])

omit [NumberField F] in
lemma exists_bounded_degree_eval_multiple {P A : F[X][X]} {t y : K} {d : ℕ} (hM : importedIsModel P t y) (hP : DegreeLe2 P d)
    (hA : DegreeLe2 A d) (hNonneg : evalBivariate5 t y A ≠ 0) :
    ∃ (V : F[X][X]) (R : F[X]), R ≠ 0 ∧ R.natDegree ≤ 2 * d * d ∧
      evalBivariate5 t y V * evalBivariate5 t y A = aeval t R := by
  classical
  have hm : P.natDegree ≠ 0 := hM.natDegree_pos.ne'
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant P A le_rfl le_rfl (Or.inl hm)
  refine ⟨q, P.resultant A, resultant_ne_zero_of_eval_ne_zero hM hNonneg, ?_, ?_⟩
  · refine (det_nat_degree_le2 _ (nat_degree_sylvester_entry_le hP hA _ _)).trans ?_
    have h1 := hP.1
    have h2 := hA.1
    nlinarith
  · have := congrArg (fun B : F[X][X] => evalBivariate5 t y B) e
    simp only [evalBivariate5, eval₂_add, eval₂_mul, hM.root, zero_mul, zero_add, eval₂_C] at this
    rw [mul_comm]
    exact this

lemma model_derivative_eval_ne_zero2 {P : F[X][X]} {t y : K} (hM : importedIsModel P t y) :
    evalBivariate5 t y (derivative P) ≠ 0 := by
  classical
  set L := F⟮t⟯ with hL
  let ψ : F[X] →ₐ[F] L := aeval (AdjoinSimple.gen F t)
  have hψ : (algebraMap L K).comp ψ.toRingHom = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    ext c
    · simp [ψ]
    · simp [ψ]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : aeval t c = 0 := by
      have := congrArg (fun r => r c) hψ
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [← this, hc, map_zero]
    exact (transcendental_iff_injective.mp hM.transcendental) (h1.trans (map_zero _).symm)
  set Q : L[X] := P.map ψ.toRingHom with hQ
  have hQDeg : Q.natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  have hpos : 0 < Q.natDegree := hQDeg ▸ hM.natDegree_pos
  have homogeneousEvaluation : ∀ p : F[X][X], aeval y (p.map ψ.toRingHom) = evalBivariate5 t y p := by
    intro p
    rw [aeval_def, eval₂_map, hψ]
    rfl
  have hDerivNe : derivative Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p => p.coeff (Q.natDegree - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have hn : Q.natDegree - 1 + 1 = Q.natDegree := Nat.sub_add_cancel hpos
    rw [hn] at hc
    have hlc : Q.coeff Q.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at hpos; exact lt_irrefl _ hpos)
    rcases mul_eq_zero.mp hc with h | h
    · exact hlc h
    · have : ((Q.natDegree - 1 : ℕ) : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Q.natDegree - 1)
      exact this h
  intro hContra
  have hRoot5 : aeval y (derivative Q) = 0 := by
    rw [hQ, derivative_map, homogeneousEvaluation]
    exact hContra
  have htop : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [hL, IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hM.adjoin_eq
  have hfin : FiniteDimensional L K :=
    Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have hint : IsIntegral L y := IsIntegral.of_finite L y
  have hrank : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, hM.natDegree_eq,
      (IntermediateField.equivOfEq htop).toLinearEquiv.finrank_eq, IntermediateField.finrank_top']
  have hle := minpoly.degree_le_of_ne_zero L y hDerivNe hRoot5
  have hlt : (derivative Q).natDegree < Q.natDegree := natDegree_derivative_lt hpos.ne'
  rw [degree_eq_natDegree (minpoly.ne_zero hint), degree_eq_natDegree hDerivNe] at hle
  have h2 := WithBot.coe_le_coe.mp hle
  exact absurd (h2.trans_lt (hlt.trans_eq (hQDeg.trans hrank.symm))) (lt_irrefl _)

end ArithmeticResults.Curves2.CurveHeightComparison
