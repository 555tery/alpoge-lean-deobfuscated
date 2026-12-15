/- Reading edition
Develops multiplicative approximations modulo successive ideal powers and uses linearized
equations to lift Taylor vanishing conditions inductively to higher powers of the
evaluation kernel.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial

private def CongruentToOrder {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem CongruentToOrder.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : CongruentToOrder m d x y) (h' : CongruentToOrder m e x' y') : CongruentToOrder m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem CongruentToOrder.one2 {R : Type} [CommRing R] (m : Ideal R) : CongruentToOrder m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem CongruentToOrder.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : CongruentToOrder m d x y) (k : ℕ) : CongruentToOrder m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using CongruentToOrder.one2 m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem CongruentToOrder.prod14 {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, CongruentToOrder m (d i) (x i) (y i)) :
    CongruentToOrder m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using CongruentToOrder.one2 m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem eq_zero_or_single_of_degree_lt_two2 {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hXk : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hXk]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNonzero
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeff_linear_mul {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def fieldTaylorHom : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def fieldEvalHom : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def linearTaylorPart (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((fieldTaylorHom s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem fieldTaylorHom_eq_map (P : MvPolynomial (Fin r) ℤ) :
    fieldTaylorHom s P = map (algebraMap (𝓞 F) F) (taylorExpansion s P) := by
  rw [taylorExpansion, map_aeval_int (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [fieldTaylorHom, Function.comp_def]

omit [NumberField F] in
private theorem fieldTaylorHom_coeff_zero (P : MvPolynomial (Fin r) ℤ) :
    (fieldTaylorHom s P).coeff 0 = fieldEvalHom s P := by
  rw [← constantCoeff_eq]
  simp only [fieldTaylorHom, fieldEvalHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from map_aeval_int _ _ P]
  simp [Function.comp_def]

private theorem mem_equations_iff_fieldEval_eq_zero (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evaluationIdeal s ↔ fieldEvalHom s P = 0 := by
  rw [evaluationIdeal, RingHom.mem_ker]
  simp only [fieldEvalHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (map_aeval_int (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem taylor_mem_vars_pow_of_congr_zero {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : congrBelowDegree a (taylorExpansion s P) 0) : fieldTaylorHom s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [fieldTaylorHom_eq_map, coeff_map, hP x hx]
  simp

private theorem taylor_mem_vars_pow_of_equations_pow {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evaluationIdeal s ^ k) :
    fieldTaylorHom s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (fieldTaylorHom s) (evaluationIdeal s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, fieldTaylorHom_coeff_zero, ← mem_equations_iff_fieldEval_eq_zero]
    exact hQ
  have := Ideal.mem_map_of_mem (fieldTaylorHom s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem taylor_approx_linear_of_mem_equations {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evaluationIdeal s) :
    CongruentToOrder (idealOfVars (Fin r) F) 1 (fieldTaylorHom s g) (linearTaylorPart s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases eq_zero_or_single_of_degree_lt_two2 x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, fieldTaylorHom_coeff_zero, (mem_equations_iff_fieldEval_eq_zero s g).1 hg]
      simp [linearTaylorPart, coeff_C_mul, coeff_X]
    · simp [linearTaylorPart, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem taylor_approx_constant (c : MvPolynomial (Fin r) ℤ) :
    CongruentToOrder (idealOfVars (Fin r) F) 0 (fieldTaylorHom s c) (C (fieldEvalHom s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, fieldTaylorHom_coeff_zero, coeff_zero_C, sub_self]

private theorem exists_left_inverse_linear_taylor_parts {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evaluationIdeal s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evaluationIdeal s)
    (htf : ∀ P ∈ evaluationIdeal s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (linearTaylorPart s (f j)) = X j := by
  classical
  set c : F := fieldEvalHom s t * ((δ : 𝓞 F) : F) with hcDef
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mem_equations_iff_fieldEval_eq_zero s t).2 h)) (by simpa using hδ)
  have hInverse : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, fieldEvalHom s (g j) * (fieldTaylorHom s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (fieldTaylorHom s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [fieldTaylorHom_eq_map, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have hPMem : P ∈ evaluationIdeal s := by
      rw [mem_equations_iff_fieldEval_eq_zero, ← fieldTaylorHom_coeff_zero, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P hPMem)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (fieldTaylorHom s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeff_linear_mul, fieldTaylorHom_coeff_zero,
      (mem_equations_iff_fieldEval_eq_zero s _).1 (hf _), (mem_equations_iff_fieldEval_eq_zero s P).1 hPMem, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [hcDef, mul_comm]
    · have hNonzero : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNonzero]
  choose g hg using hInverse
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (fieldTaylorHom s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * fieldEvalHom s (g i j)
  have hHB : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hBH : B * H = 1 := mul_eq_one_comm.1 hHB
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hEntry : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hBH j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [linearTaylorPart, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hEntry]

private theorem homogeneous_eval_mem_equations_succ {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evaluationIdeal s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evaluationIdeal s)
    (htf : ∀ P ∈ evaluationIdeal s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hSubstMem : fieldTaylorHom s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ evaluationIdeal s ^ (n + 1) := by
  classical
  obtain ⟨σ, hSigma, hSigmaSpec⟩ := exists_left_inverse_linear_taylor_parts s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (fieldEvalHom s) W with hVDef2
  have hDiffMem2 : fieldTaylorHom s (aeval f W) - aeval (linearTaylorPart s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : fieldTaylorHom s (aeval f W) =
        ∑ d ∈ W.support, fieldTaylorHom s (W.coeff d) * ∏ i, fieldTaylorHom s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (linearTaylorPart s ∘ f) V =
        ∑ d ∈ W.support, C (fieldEvalHom s (W.coeff d)) * ∏ i, linearTaylorPart s (f i) ^ d i := by
      rw [hVDef2, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hCoeff := hW d (mem_support_iff.1 hd)
    have h := (taylor_approx_constant s (W.coeff d)).mul (CongruentToOrder.prod14 Finset.univ d
      (fun i => fieldTaylorHom s (f i) ^ d i) (fun i => linearTaylorPart s (f i) ^ d i)
      fun i _ => by simpa using (taylor_approx_linear_of_mem_equations s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hCoeff] at h
    exact h.2
  have hV : aeval (linearTaylorPart s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hSubstMem hDiffMem2
    rwa [sub_sub_cancel] at this
  have hSigmaV : σ (aeval (linearTaylorPart s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hSigmaSpec]
    exact aeval_X_left_apply V
  have hMapLe : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hSigma i
  have hVMem : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hSigmaV] at this
    exact Ideal.pow_right_mono hMapLe _ this
  have hcoeff : ∀ d, W.coeff d ∈ evaluationIdeal s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mem_equations_iff_fieldEval_eq_zero]
    have := (mem_pow_idealOfVars_iff' _ _).1 hVMem d (by rw [hW d h0]; omega)
    rwa [hVDef2, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem mul_pow_mem_equations_succ {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evaluationIdeal s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evaluationIdeal s)
    (htf : ∀ P ∈ evaluationIdeal s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evaluationIdeal s ^ n)
    (hSubstPow : fieldTaylorHom s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ evaluationIdeal s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evaluationIdeal s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have hPowMem : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evaluationIdeal s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evaluationIdeal s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at hPowMem
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWEq⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 hPowMem
  set W' := homogeneousComponent n W with hWDef
  have hDiffMem : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, hWDef, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPsiDiff : ψ (W - W') ∈ evaluationIdeal s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hDiffMem
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hHomog : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [hWDef, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hShiftMem : fieldTaylorHom s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWEq, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hSubstPow) (taylor_mem_vars_pow_of_equations_pow s hPsiDiff)
  rw [← hWEq, hsplit]
  exact Ideal.add_mem _ (homogeneous_eval_mem_equations_succ s hδ hdiff hf ht htf n W' hHomog hShiftMem) hPsiDiff

end Expansion

theorem taylor_vanishing_of_generator_property : taylorVanishingReduction := by
  intro hAux F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hPMemPow : P ∈ evaluationIdeal s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hSubstPow := taylor_mem_vars_pow_of_congr_zero s hP
    by_contra hnot
    have hColonNe : (evaluationIdeal s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evaluationIdeal s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, hMax⟩ := Ideal.exists_le_maximal _ hColonNe
    by_cases hIM : evaluationIdeal s ≤ M
    · obtain ⟨f, hf, t, hT, htf⟩ := hAux F r s M hsurj hM hIM
      have hmem := mul_pow_mem_equations_succ s hδ hdiff hf (fun h => hT (hIM h)) htf n hPMemPow hSubstPow
      have : t ^ n ∈ M := hMax (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact hT (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huNotMem⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evaluationIdeal s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huNotMem (hM.isPrime.mem_of_pow_mem _ (hMax this))

end ArithmeticCore.NumberFields
