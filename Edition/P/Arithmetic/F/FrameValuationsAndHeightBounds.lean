/- Reading edition
Combines local valuation estimates, monic root bounds and weighted counts of finite places
to control polynomial evaluations and exceptional places for number field frames.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace uniformizer_dvd_of_reduction_zero

theorem le_exp_neg_one_of_lt_one4 (x : WithZero (Multiplicative ℤ)) (hx : x < 1) :
    x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h] at hx ⊢
  rw [WithZero.exp_lt_one_iff] at hx
  rw [WithZero.exp_le_exp]
  omega

theorem le_exp_neg_of_pow_le_exp_neg_seven (x : WithZero (Multiplicative ℤ)) (a m : ℕ) (ha : 0 < a)
    (hm : m * a ≤ 6 + a) (hx : x ^ a ≤ WithZero.exp (-7 : ℤ)) :
    x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases h : x = 0
  · rw [h]; exact zero_le
  rw [← WithZero.exp_log h, ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at hx
  rw [← WithZero.exp_log h, WithZero.exp_le_exp]
  have hm' : (m : ℤ) * a ≤ 6 + a := by exact_mod_cast hm
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  by_contra hc
  push Not at hc
  nlinarith

theorem exp_neg_nat_pow (m k : ℕ) :
    WithZero.exp (-(m : ℤ)) ^ k = WithZero.exp (-((m * k : ℕ) : ℤ)) := by
  rw [← WithZero.exp_nsmul]
  congr 1
  push_cast
  rw [nsmul_eq_mul]
  ring

theorem factor_mul_div_exponent (n : ℕ) (a : Fin 7) : branchExponent a * (quadraticDegreeBound n / branchExponent a) = quadraticDegreeBound n := by
  apply Nat.mul_div_cancel'
  have h : branchExponent a ∣ 84 := by fin_cases a <;> decide
  exact dvd_mul_of_dvd_left h _

theorem valuation_div_le_one2 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x φ : K) (hφ : φ ≠ 0) (hx : v x ≤ v φ) : v (x / φ) ≤ 1 := by
  have hφ' : v φ ≠ 0 := (Valuation.ne_zero_iff v).mpr hφ
  rw [Valuation.map_div]
  exact (div_le_one₀ (zero_lt_iff.mpr hφ')).mpr hx

theorem valuation_alpha_le_of_relations {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (hFirstFamily p g h α : K) (E : Fin 4 → Fin 7 → Fin 7 → K) (l : Fin 4 → K)
    (hF0 : hFirstFamily ≠ 0) (hWitness : v hFirstFamily < 1)
    (hp : v p ≤ v (hFirstFamily ^ (2 * n ^ 2))) (hg : v g ≤ v (hFirstFamily ^ (2 * n ^ 2)))
    (hh : v h ≤ v (hFirstFamily ^ (2 * n ^ 2))) (hE : ∀ i a j, v (E i a j) ≤ v (hFirstFamily ^ (2 * n ^ 2)))
    (hl : ∀ i, v (l i) = 1 ∨ v (l i) ≤ WithZero.exp (-7 : ℤ))
    (r1 : p ^ n = hFirstFamily * g * (hFirstFamily ^ (2 * n ^ 2)) ^ (n - 1))
    (r2 : ∑ i, ∑ a, E i a 0 = hFirstFamily ^ (2 * n ^ 2) + hFirstFamily * h)
    (hImageEq2 : ∀ i a, a ≠ 0 →
      E i a 0 * l i * hFirstFamily ^ (2 * n ^ 2) = p * E i a 1 + hFirstFamily * E i a 2 * hFirstFamily ^ (2 * n ^ 2))
    (evalFour : ∀ i a, a ≠ 0 →
      E i a 0 * p ^ (a : ℕ) = (l i * E i a 3 + hFirstFamily ^ 7 * E i a 4) * (hFirstFamily ^ (2 * n ^ 2)) ^ (a : ℕ))
    (hRAux2 : ∀ i a, (E i a 0 * α - hFirstFamily ^ quadraticDegreeBound n * E i a 6) * (hFirstFamily ^ (2 * n ^ 2)) ^ (quadraticDegreeBound n / branchExponent a) =
      p ^ (quadraticDegreeBound n / branchExponent a) * E i a 5) :
    v α ≤ WithZero.exp (-(quadraticDegreeBound n : ℤ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [pow_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.zero_sub] at r1 hg
    have h1 : v (hFirstFamily * g) < 1 := by
      rw [Valuation.map_mul, map_one] at *
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hg) hWitness
    rw [← r1, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set φ := hFirstFamily ^ (2 * (m + 1) ^ 2) with hPhiEq4
  have hPhiNonneg : φ ≠ 0 := pow_ne_zero _ hF0
  set N := quadraticDegreeBound (m + 1) with hN
  set ϖ := p / φ with hUniformizerDef
  set γ := g / φ with hGammaDef2
  set η := h / φ with hEtaDef
  set e : Fin 4 → Fin 7 → Fin 7 → K := fun i a j => E i a j / φ with heDef
  have hγ : v γ ≤ 1 := valuation_div_le_one2 v _ _ hPhiNonneg hg
  have hη : v η ≤ 1 := valuation_div_le_one2 v _ _ hPhiNonneg hh
  have he : ∀ i a j, v (e i a j) ≤ 1 := fun i a j => valuation_div_le_one2 v _ _ hPhiNonneg (hE i a j)
  have hUniformizerPow : ϖ ^ (m + 1) = hFirstFamily * γ := by
    simp only [hUniformizerDef, hGammaDef2, div_pow, r1, Nat.add_sub_cancel]
    field_simp
    ring
  have hsum : ∑ i, ∑ a, e i a 0 = 1 + hFirstFamily * η := by
    simp only [heDef, hEtaDef]
    simp_rw [← Finset.sum_div]
    rw [r2]
    field_simp
  have h1 : ∀ i a, a ≠ 0 → e i a 0 * l i = ϖ * e i a 1 + hFirstFamily * e i a 2 := by
    intro i a ha
    simp only [heDef, hUniformizerDef]
    field_simp
    linear_combination hImageEq2 i a ha
  have h2 : ∀ i a, a ≠ 0 →
      e i a 0 * ϖ ^ (a : ℕ) = l i * e i a 3 + hFirstFamily ^ 7 * e i a 4 := by
    intro i a ha
    simp only [heDef, hUniformizerDef, div_pow]
    field_simp
    linear_combination evalFour i a ha
  have h3 : ∀ i a, e i a 0 * α = ϖ ^ (N / branchExponent a) * e i a 5 + hFirstFamily ^ N * e i a 6 := by
    intro i a
    simp only [heDef, hUniformizerDef, div_pow]
    field_simp
    linear_combination hRAux2 i a
  have hvLeExpNegOne : v hFirstFamily ≤ WithZero.exp (-1 : ℤ) := le_exp_neg_one_of_lt_one4 _ hWitness
  have hOneLeVarpi : v ϖ < 1 := by
    by_contra hc
    have hle : 1 ≤ v ϖ ^ (m + 1) := one_le_pow_of_one_le' (not_lt.mp hc) _
    rw [← map_pow, hUniformizerPow, Valuation.map_mul] at hle
    exact absurd (lt_of_le_of_lt (mul_le_of_le_one_right' hγ) hWitness) (not_lt.mpr hle)
  obtain ⟨i, a, hia⟩ : ∃ i a, v (e i a 0) = 1 := by
    by_contra hno
    push Not at hno
    have hlt : v (∑ i, ∑ a, e i a 0) < 1 :=
      Valuation.map_sum_lt v one_ne_zero fun i _ => Valuation.map_sum_lt v one_ne_zero
        fun a _ => lt_of_le_of_ne (he i a 0) (hno i a)
    have hs : v (hFirstFamily * η) < 1 := by
      rw [Valuation.map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hη) hWitness
    rw [hsum, Valuation.map_one_add_of_lt v hs] at hlt
    exact lt_irrefl _ hlt
  have hvPowSevenLe : v (hFirstFamily ^ 7) ≤ WithZero.exp (-7 : ℤ) := by
    rw [map_pow]
    refine (pow_le_pow_left' hvLeExpNegOne 7).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul]; rfl
  have hm : v ϖ ≤ WithZero.exp (-(branchExponent a : ℤ)) := by
    by_cases ha : a = 0
    · subst ha
      simpa [branchExponent] using le_exp_neg_one_of_lt_one4 _ hOneLeVarpi
    have hLamBound2 : v (l i) < 1 := by
      have hq := congrArg v (h1 i a ha)
      rw [Valuation.map_mul, hia, one_mul] at hq
      rw [hq]
      refine Valuation.map_add_lt v ?_ ?_
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 1)) hOneLeVarpi
      · rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (he i a 2)) hWitness
    have hSevenBound : v (l i) ≤ WithZero.exp (-7 : ℤ) :=
      (hl i).resolve_left (ne_of_lt hLamBound2)
    have haPos : 0 < (a : ℕ) := Nat.pos_of_ne_zero fun h => ha (Fin.ext h)
    apply le_exp_neg_of_pow_le_exp_neg_seven _ a (branchExponent a) haPos
    · simp only [branchExponent, ha, ↓reduceIte]; exact Nat.div_mul_le_self _ _
    · have hq := congrArg v (h2 i a ha)
      rw [Valuation.map_mul, hia, one_mul, map_pow] at hq
      rw [hq]
      refine Valuation.map_add_le v ?_ ?_
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 3)).trans hSevenBound
      · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 4)).trans hvPowSevenLe
  have hPowBound8 : v (ϖ ^ (N / branchExponent a)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' hm _).trans (le_of_eq ?_)
    rw [exp_neg_nat_pow, hN, factor_mul_div_exponent]
  have hProj2 : v (hFirstFamily ^ N) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [map_pow]
    refine (pow_le_pow_left' hvLeExpNegOne N).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have hq := congrArg v (h3 i a)
  rw [Valuation.map_mul, hia, one_mul] at hq
  rw [hq]
  refine Valuation.map_add_le v ?_ ?_
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 5)).trans hPowBound8
  · rw [Valuation.map_mul]; exact (mul_le_of_le_one_right' (he i a 6)).trans hProj2

theorem coeff_aeval_first_variable {F : Type} [Field F] (r : Polynomial F) (k : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).coeff (Finsupp.single 0 k) =
      r.coeff k := by
  conv_lhs => rw [r.as_sum_support]
  simp only [map_sum, Polynomial.aeval_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Finsupp.single_injective 0 h) hb
  · intro hk
    simp [Polynomial.notMem_support_iff.mp hk]

theorem eval_aeval_first_variable {F : Type} [Field F] (r : Polynomial F) (x0 hyPos : F) :
    MvPolynomial.eval ![x0, hyPos] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, hyPos] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem eval_up_eq_aeval {F : Type} [Field F] (f : Polynomial ℤ) (x0 hyPos : F) :
    MvPolynomial.eval ![x0, hyPos] (up f F) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem valuation_monic_root_le_one {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (n : ℕ) (hn : 1 ≤ n) (e : K) (a : Fin n → K) (ha : ∀ j, w (a j) ≤ 1)
    (h : e ^ n + ∑ j, a j * e ^ (j : ℕ) = 0) : w e ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have he : e ^ n = -∑ j, a j * e ^ (j : ℕ) := eq_neg_of_add_eq_zero_left h
  have hsum : w (∑ j, a j * e ^ (j : ℕ)) ≤ w e ^ (n - 1) := by
    refine w.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    calc w (a j) * w e ^ (j : ℕ) ≤ 1 * w e ^ (n - 1) := by
          refine mul_le_mul' (ha j) (pow_le_pow_right' hlt.le ?_)
          have := j.isLt; omega
      _ = w e ^ (n - 1) := one_mul _
  have h1 : w e ^ n ≤ w e ^ (n - 1) := by
    rw [← map_pow, he, Valuation.map_neg]; exact hsum
  have h2 : w e ^ (n - 1) < w e ^ n := pow_lt_pow_right₀ hlt (by omega)
  exact absurd h1 (not_le.mpr h2)

theorem valuation_eval_le_of_monic_relation {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F) (x y : F)
    (hW : IntegralWithBoundedCoeffs n f Φ (fun q => v.valuation F q ≤ 1) P) (hΦ : eval ![x, y] Φ = 0)
    (hx : v.valuation F x ≤ 1) (hy : v.valuation F y ≤ 1) (hfx : Polynomial.aeval x f ≠ 0) :
    v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
  obtain ⟨-, r, hrBound8, hDivEq2⟩ := hW
  obtain ⟨q, hq⟩ := hDivEq2
  have h0 := congrArg (MvPolynomial.eval ![x, y]) hq
  rw [map_mul, hΦ, zero_mul] at h0
  simp only [map_add, map_sum, map_mul, map_pow, eval_aeval_first_variable, eval_up_eq_aeval] at h0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at h0
  have hc : ∀ j k, v.valuation F ((r j).coeff k) ≤ 1 := by
    intro j k
    have := (hrBound8 j).2 (Finsupp.single 0 k)
    rwa [coeff_aeval_first_variable] at this
  have hrj : ∀ j, v.valuation F ((r j).eval x) ≤ 1 := by
    intro j
    rw [Polynomial.eval_eq_sum_range]
    refine (v.valuation F).map_sum_le fun k _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (hc j k) (pow_le_one' hx _)
  set p := MvPolynomial.eval ![x, y] P with hp
  set φ := Polynomial.aeval x f ^ (2 * n ^ 2) with hφ
  have hPhiNonneg : φ ≠ 0 := pow_ne_zero _ hfx
  have hpe : p = p / φ * φ := (div_mul_cancel₀ p hPhiNonneg).symm
  set e := p / φ with he
  have key : φ ^ n * (e ^ n + ∑ j : Fin n, (r j).eval x * e ^ (j : ℕ)) = 0 := by
    rw [← h0, hpe, mul_add, Finset.mul_sum, mul_pow, mul_comm (φ ^ n)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) + (n - j) = n := by have := j.isLt; omega
    rw [show φ ^ n = φ ^ (j : ℕ) * φ ^ (n - j) by rw [← pow_add, hj]]
    ring
  have hee : v.valuation F e ≤ 1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hPhiNonneg
    · exact valuation_monic_root_le_one (v.valuation F) n hn e _ hrj h
  rw [hpe, map_mul]
  exact mul_le_of_le_one_left' hee

theorem support_card_le_degree_square {F : Type} [Field F] (D : ℕ) (P : MvPolynomial (Fin 2) F)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (P.support : Set (Fin 2 →₀ ℕ)) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    ext i
    fin_cases i
    · exact hab.1
    · exact hab.2
  rw [← Finset.card_image_of_injOn hinj]
  calc _ ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
        have hdeg : (m.sum fun _ e => e) ≤ D := (le_totalDegree hm).trans hP
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
        simp only [Finset.mem_product, Finset.mem_range]
        omega
    _ = (D + 1) ^ 2 := by simp [sq]

theorem coeff_predicate_of_support {F : Type} [Field F] (Q' : F → Prop) (h0 : Q' 0)
    (R : MvPolynomial (Fin 2) F) (h : ∀ m ∈ R.support, Q' (R.coeff m)) :
    ∀ m, Q' (R.coeff m) := by
  intro m
  by_cases hm : m ∈ R.support
  · exact h m hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact h0

theorem exists_finite_relation_coeffs {F : Type} [Field F] (n : ℕ) (f : Polynomial ℤ) (Φ P : MvPolynomial (Fin 2) F)
    (Q : F → Prop) (hW : IntegralWithBoundedCoeffs n f Φ Q P) :
    ∃ S : Finset F, S.card ≤ (n + 1) * (auxDegreeBound3 n + 1) ^ 2 ∧ (∀ q ∈ S, Q q) ∧
      ∀ Q' : F → Prop, Q' 0 → (∀ q ∈ S, Q' q) → IntegralWithBoundedCoeffs n f Φ Q' P := by
  unfold ArithmeticCore.DiophantineExamples.Field.IntegralWithBoundedCoeffs ArithmeticCore.DiophantineExamples.ExplicitInequalities2.withinBounds at hW ⊢
  obtain ⟨⟨hNatDegEq, hPQ⟩, r, hr, hDivEq2⟩ := hW
  classical
  refine ⟨P.support.image P.coeff ∪ Finset.univ.biUnion (fun j : Fin n =>
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff), ?_, ?_, ?_⟩
  · calc _ ≤ (P.support.image P.coeff).card + (Finset.univ.biUnion (fun j : Fin n =>
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).support.image
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) (r j)).coeff)).card :=
          Finset.card_union_le _ _
      _ ≤ (auxDegreeBound3 n + 1) ^ 2 + ∑ _j : Fin n, (auxDegreeBound3 n + 1) ^ 2 := by
          refine add_le_add (Finset.card_image_le.trans (support_card_le_degree_square _ _ hNatDegEq))
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_))
          exact Finset.card_image_le.trans (support_card_le_degree_square _ _ (hr j).1)
      _ = (n + 1) * (auxDegreeBound3 n + 1) ^ 2 := by simp; ring
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hq
      exact hPQ m
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hj
      exact (hr j).2 m
  · intro Q' h0 hS
    refine ⟨⟨hNatDegEq, coeff_predicate_of_support Q' h0 P fun m hm =>
      hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))⟩, r, fun j => ⟨(hr j).1,
        coeff_predicate_of_support Q' h0 _ fun m hm => hS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))⟩, hDivEq2⟩

theorem sum_exponents_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem eq_single_one_of_coords (m : Fin 2 →₀ ℕ) (k : ℕ) (h0 : m 0 = 0) (h1 : m 1 = k) :
    m = Finsupp.single 1 k := by
  ext i; fin_cases i <;> simp [h0, h1]

theorem one_le_totalDegree_of_irreducible (Ψ : MvPolynomial (Fin 2) ℤ)
    (h : Irreducible (map (Int.castRingHom ℚ) Ψ)) : 1 ≤ Ψ.totalDegree := by
  by_contra h0
  have hC : Ψ = C (Ψ.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  rw [hC, map_C] at h
  by_cases hz : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
  · rw [hz, C_0] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((IsUnit.mk0 _ hz).map C)

theorem top_coeff_eq_pure_y_coeff (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  have key : ∀ (m : Fin 2 →₀ ℕ) (r : ℤ) (j : ℕ),
      (aeval ![(1 : Polynomial ℚ), Polynomial.X] (monomial m r)).coeff j =
        if j = m 1 then (r : ℚ) else 0 := by
    intro m r j
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast,
      ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
  · rw [key]; simp
  · intro m hm hNonzero
    rw [Finset.mem_filter] at hm
    rw [key]
    split_ifs with hj
    · exfalso
      apply hNonzero
      have h2 := hm.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      exact eq_single_one_of_coords m _ (by omega) hj.symm
    · rfl
  · intro hn
    rw [key]
    have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) = 0 := by
      by_contra hc
      exact hn (Finset.mem_filter.mpr
        ⟨MvPolynomial.mem_support_iff.mpr hc, by simp [Finsupp.degree_single]⟩)
    simp [hc]

theorem valuation_int_cast_le_one3 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  have h := v.valuation_le_one (K := F) (m : 𝓞 F)
  simpa using h

theorem valuation_y_le_one_of_unit_coeff {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (Ψ : MvPolynomial (Fin 2) ℤ) (x y : F)
    (hPoint4 : aeval ![x, y] Ψ = 0) (hx : v.valuation F x ≤ 1)
    (hl : v.valuation F (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) = 1) :
    v.valuation F y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; rw [h] at hl; simp at hl
  have hsum : ∑ m ∈ Ψ.support, (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) = 0 := by
    rw [← hPoint4, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hy0 : v.valuation F y ≠ 0 := ne_of_gt (lt_trans zero_lt_one hy)
  have hlt : v.valuation F (∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1)) < v.valuation F y ^ Ψ.totalDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) fun m hm => ?_
    obtain ⟨hNonzero, hm⟩ := Finset.mem_erase.mp hm
    have hle := le_totalDegree hm
    rw [sum_exponents_fin_two] at hle
    have hlt : m 1 < Ψ.totalDegree := by
      by_contra hc
      exact hNonzero (eq_single_one_of_coords m _ (by omega) (by omega))
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    calc _ ≤ 1 * (1 * v.valuation F y ^ m 1) := by
          gcongr
          · exact valuation_int_cast_le_one3 v _
          · exact pow_le_one' hx _
      _ = v.valuation F y ^ m 1 := by simp
      _ < v.valuation F y ^ Ψ.totalDegree := pow_lt_pow_right₀ hy hlt
  have heq : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 Ψ.totalDegree),
      (Ψ.coeff m : F) * (x ^ m 0 * y ^ m 1) =
      -((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : F) *
        (x ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 0 *
          y ^ (Finsupp.single 1 Ψ.totalDegree : Fin 2 →₀ ℕ) 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
  rw [heq, Valuation.map_neg, Valuation.map_mul, hl] at hlt
  simp at hlt

theorem exists_integer_combination_eq_one {F : Type} [Field F] (c : Fin 4 → Fin 3 → ℤ)
    (hSmallDist : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y) (x y : F) :
    ∃ w : Fin 3 → ℤ, ∑ k : Fin 3, (w k : F) * ratio_scalar_descends c 1 x y k.castSucc = 1 := by
  choose Z X' Y' hDataZ using fun i : Fin 3 =>
    hSmallDist (fun k => if k = i.castSucc then 1 else if k = 3 then -1 else 0)
      (by fin_cases i <;> simp [Fin.sum_univ_four])
  have hCAux5 : (Matrix.of fun k j => c k.castSucc j : Matrix (Fin 3) (Fin 3) ℤ) *
      Matrix.of (fun j i => ![Z i, X' i, Y' i] j) = 1 := by
    ext k i
    have h := congrFun (hDataZ i) k.castSucc
    simp only [ratio_scalar_descends, Int.cast_id] at h
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> simp at h ⊢ <;> linarith
  have hCharAux3 := mul_eq_one_comm.mp hCAux5
  have e0 : Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 = 1 := by
    have h := congrFun (congrFun hCharAux3 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e1 : Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 = 0 := by
    have h := congrFun (congrFun hCharAux3 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have e2 : Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 = 0 := by
    have h := congrFun (congrFun hCharAux3 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have hNormEq17 : ((Z 0 * c 0 0 + Z 1 * c 1 0 + Z 2 * c 2 0 : ℤ) : F) = 1 := by rw [e0]; simp
  have e1_2 : ((Z 0 * c 0 1 + Z 1 * c 1 1 + Z 2 * c 2 1 : ℤ) : F) = 0 := by rw [e1]; simp
  have hGramEq2 : ((Z 0 * c 0 2 + Z 1 * c 1 2 + Z 2 * c 2 2 : ℤ) : F) = 0 := by rw [e2]; simp
  push_cast at hNormEq17 e1_2 hGramEq2
  refine ⟨Z, ?_⟩
  simp only [Fin.sum_univ_three, ratio_scalar_descends]
  have c1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [Fin.castSucc_zero, c1, c2]
  linear_combination hNormEq17 + x * e1_2 + y * hGramEq2

theorem frame_exists_bounded_unit_control {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) :
    1 ≤ n ∧ ∃ lam : ℤ, lam ≠ 0 ∧ |lam| ≤ 2 ^ n ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≤ 1 → v.valuation F (lam : F) = 1 →
        v.valuation F y ≤ 1 ∧ (∀ i, v.valuation F (ratio_scalar_descends c 1 x y i) ≤ 1) ∧
          ∃ i, v.valuation F (ratio_scalar_descends c 1 x y i) = 1 := by
  obtain ⟨⟨⟨hdeg, hCoeffBound⟩, -⟩, hirr, ⟨hEstimate20, hsep, -⟩, -, hSmallDist, ⟨-, -, hPoint4⟩⟩ := hF
  have hLowerBound27 : 1 ≤ Ψ.totalDegree := one_le_totalDegree_of_irreducible Ψ hirr
  have hLowerBound : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
    have hNonzero : (top Ψ).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsep.ne_zero
    rw [Polynomial.leadingCoeff, hEstimate20, top_coeff_eq_pure_y_coeff] at hNonzero
    exact_mod_cast hNonzero
  have hmem : Finsupp.single 1 Ψ.totalDegree ∈ Ψ.support := MvPolynomial.mem_support_iff.mpr hLowerBound
  have hLeadingCoeffNatAbs : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)).natAbs ≤ 2 ^ n :=
    le_trans (Finset.single_le_sum (f := fun m => (Ψ.coeff m).natAbs)
      (fun _ _ => Nat.zero_le _) hmem) hCoeffBound
  refine ⟨le_trans hLowerBound27 hdeg, Ψ.coeff (Finsupp.single 1 Ψ.totalDegree), hLowerBound, ?_, ?_⟩
  · rw [Int.abs_eq_natAbs]; exact_mod_cast hLeadingCoeffNatAbs
  intro v hx hl
  have hy : v.valuation F y ≤ 1 := valuation_y_le_one_of_unit_coeff v Ψ x y hPoint4 hx hl
  have hLin2 : ∀ i, v.valuation F (ratio_scalar_descends c 1 x y i) ≤ 1 := by
    intro i
    simp only [ratio_scalar_descends]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_one' (valuation_int_cast_le_one3 v _) (by simp)
    · rw [Valuation.map_mul]; exact mul_le_one' (valuation_int_cast_le_one3 v _) hx
    · rw [Valuation.map_mul]; exact mul_le_one' (valuation_int_cast_le_one3 v _) hy
  refine ⟨hy, hLin2, ?_⟩
  obtain ⟨w, hw⟩ := exists_integer_combination_eq_one c hSmallDist x y
  by_contra hno
  push Not at hno
  have hlt : ∀ i, v.valuation F (ratio_scalar_descends c 1 x y i) < 1 := fun i => lt_of_le_of_ne (hLin2 i) (hno i)
  have h1 : v.valuation F (∑ k : Fin 3, (w k : F) * ratio_scalar_descends c 1 x y k.castSucc) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [Valuation.map_mul]
    calc _ ≤ 1 * v.valuation F (ratio_scalar_descends c 1 x y k.castSucc) := by
          gcongr; exact valuation_int_cast_le_one3 v _
      _ < 1 := by rw [one_mul]; exact hlt _
  rw [hw, Valuation.map_one] at h1
  exact lt_irrefl _ h1

theorem valuation_dichotomy_of_ratio_gap {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (s l : Fin 4 → F) (b : F) (hs : ∀ i, s i = b * l i) (hs0 : ∀ i, s i ≠ 0)
    (hl : ∀ i, v.valuation F (l i) ≤ 1) (hLamBound2 : ∃ i, v.valuation F (l i) = 1)
    (hw : ¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) :
    ∀ i, v.valuation F (l i) = 1 ∨ v.valuation F (l i) ≤ WithZero.exp (-7 : ℤ) := by
  obtain ⟨j, hj⟩ := hLamBound2
  have hb : b ≠ 0 := by
    intro hb
    exact hs0 0 (by rw [hs 0, hb, zero_mul])
  have hvb : v.valuation F b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hq : ∀ i, v.valuation F (s i / s j) = v.valuation F (l i) := by
    intro i
    rw [map_div₀, hs i, hs j, map_mul, map_mul, hj, mul_one, mul_div_cancel_left₀ _ hvb]
  intro i
  by_contra hcon
  obtain ⟨h1, h7⟩ := not_or.mp hcon
  apply hw
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro k
    rw [hs k, hs j, map_mul, map_mul, hj, mul_one]
    exact mul_le_of_le_one_right' (hl k)
  · rw [hq i]
    exact lt_of_le_of_ne (hl i) h1
  · rw [hq i]
    exact not_le.mp h7

theorem eval_eq_zero_of_dvd {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (x0 hyPos : K)
    (hPoint4 : MvPolynomial.eval ![x0, hyPos] Φ = 0) (P : MvPolynomial (Fin 2) K) (hP : Φ ∣ P) :
    MvPolynomial.eval ![x0, hyPos] P = 0 := by
  obtain ⟨Q, rfl⟩ := hP
  rw [map_mul, hPoint4, zero_mul]

theorem eval_lifted_integer_polynomial {K : Type} [Field K] (f : Polynomial ℤ) (x0 hyPos : K) :
    MvPolynomial.eval ![x0, hyPos] (up f K) = Polynomial.aeval x0 f := by
  unfold up
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp
  · simp

theorem eval_linear_form {K : Type} [Field K] (c : Fin 4 → Fin 3 → ℤ) (x0 hyPos : K) (i : Fin 4) :
    MvPolynomial.eval ![x0, hyPos] (ratio_scalar_descends c 1 (X 0) (X 1) i) = ratio_scalar_descends c 1 x0 hyPos i := by
  simp [ratio_scalar_descends]

theorem eval_embedded_polynomial {K : Type} [Field K] (r : Polynomial K) (x0 hyPos : K) :
    MvPolynomial.eval ![x0, hyPos] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r) =
      r.eval x0 := by
  have := MvPolynomial.eval_toMvPolynomial ![x0, hyPos] (0 : Fin 2) r
  simpa [Polynomial.toMvPolynomial] using this

theorem mulHeight_int_div_one {F : Type} [Field F] [NumberField F] (a : ℤ) :
    mulHeight₁ ((a : F) / ((1 : ℤ) : F)) = max |(a : ℝ)| |((1 : ℤ) : ℝ)| ^ totalWeight F := by
  have hx : ![(a : F), ((1 : ℤ) : F)] ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this
  rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hx]
  have hfin : ∀ w : FinitePlace F, ⨆ i, w (![(a : F), ((1 : ℤ) : F)] i) = 1 := by
    intro w
    have hWitness : IsNonarchimedean (w ·) := FinitePlace.add_le w
    have H (n : ℤ) : w n ≤ 1 := hWitness.apply_intCast_le_one (map_zero_le w 1) (map_one w)
      (map_neg_eq_map w)
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · fin_cases i <;> simp [H]
    · exact Finite.le_ciSup_of_le 1 (by simp)
  have hSup4 : ∀ v : InfinitePlace F, ⨆ i, v (![(a : F), ((1 : ℤ) : F)] i) =
      max |(a : ℝ)| |((1 : ℤ) : ℝ)| := by
    intro v
    have e (i : Fin 2) : v (![(a : F), ((1 : ℤ) : F)] i) = ![|(a : ℝ)|, |((1 : ℤ) : ℝ)|] i := by
      fin_cases i <;> simp [InfinitePlace.map_intCast, Int.norm_eq_abs]
    simp_rw [e]
    exact eq_of_forall_ge_iff <| by simp [ciSup_le_iff, Fin.forall_fin_two]
  simp_rw [hfin, hSup4, finprod_one, mul_one, Finset.prod_pow_eq_pow_sum,
    ← NumberField.totalWeight_eq_sum_mult]

theorem height_inv_int_le_of_abs_le_two_pow {F : Type} [Field F] [NumberField F] (n : ℕ) (lam : ℤ) (hLamBound : lam ≠ 0)
    (hle : |lam| ≤ 2 ^ n) : ht ((lam : F)⁻¹) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 : (1 : ℝ) ≤ |(lam : ℝ)| := by
    have : (1 : ℤ) ≤ |lam| := Int.one_le_abs hLamBound
    exact_mod_cast this
  have hH : mulHeight₁ (lam : F) = |(lam : ℝ)| ^ finrank ℚ F := by
    have := mulHeight_int_div_one (F := F) lam
    simp only [Int.cast_one, div_one, abs_one] at this
    rw [this, max_eq_left h1, NumberField.totalWeight_eq_finrank]
  have h2 : |(lam : ℝ)| ≤ 2 ^ n := by exact_mod_cast hle
  unfold ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_eq_log_mulHeight₁, hH, Real.log_pow,
    div_le_iff₀ hd]
  have h3 : Real.log |(lam : ℝ)| ≤ n := by
    calc Real.log |(lam : ℝ)| ≤ Real.log (2 ^ n) :=
          Real.log_le_log (by linarith) h2
      _ = n * Real.log 2 := by rw [Real.log_pow]
      _ ≤ n * 1 := by
          gcongr
          have := Real.log_two_lt_d9
          linarith
      _ = n := mul_one _
  nlinarith

theorem exists_auxiliary_with_valuation_bound {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hFApplied : Frame n Ψ c s b x y) (J : ℕ)
    (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) F) (hΦ : eval ![x, y] Φ = 0)
    (hC : ExistsIntegralCertificate n c f Φ fun q => ht q ≤ J) (hfx : Polynomial.aeval x f ≠ 0) :
    ∃ (A : MvPolynomial (Fin 2) F) (r : Polynomial F) (S : Finset F),
      withinBounds n F (fun q => ht q ≤ J) A ∧ A.totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧ r.Monic ∧
      withinBounds n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r) ∧
      (eval ![x, y] A = 0 → Polynomial.aeval x r = 0) ∧
      S.card ≤ 400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2 ∧ (∀ q ∈ S, ht q ≤ J + n) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (∀ q ∈ S, v.valuation F q ≤ 1) → v.valuation F x ≤ 1 →
        v.valuation F (Polynomial.aeval x f) < 1 →
        (¬ ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) →
        v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-(quadraticDegreeBound n : ℤ)) := by
  obtain ⟨pp, g, h, A, U, r, E, hCompAux2, hWBound, hA, hUCondition, hdeg, hr, hrBound8, hZRight, hOneLeZ, hZ2, hZInv⟩ := hC
  obtain ⟨_hn, lam, hLamNonneg, hExtendBound, hloc⟩ := frame_exists_bounded_unit_control n Ψ c s b x y hFApplied
  choose! T hTcard hPowLeT hPointwise22 using fun P (hP : IntegralWithBoundedCoeffs n f Φ (fun q => ht q ≤ J) P) =>
    exists_finite_relation_coeffs n f Φ P _ hP
  have hWp : IntegralWithBoundedCoeffs n f Φ (fun q => ht q ≤ J) pp := hCompAux2 pp (by simp)
  have hNatDeg2 : IntegralWithBoundedCoeffs n f Φ (fun q => ht q ≤ J) g := hCompAux2 g (by simp)
  have hDerivativeSpec : IntegralWithBoundedCoeffs n f Φ (fun q => ht q ≤ J) h := hCompAux2 h (by simp)
  set S : Finset F := ((T pp ∪ T g ∪ T h) ∪ (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
    (fun t => T (E t.1 t.2.1 t.2.2))) ∪ {(lam : F)⁻¹} with hS4
  have hsub : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) → ∀ q ∈ T P, q ∈ S := by
    intro P hP q hq
    simp only [hS4, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rcases hP with rfl | rfl | rfl | ⟨i, a, j, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl hq)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
    · exact Or.inl (Or.inl (Or.inr hq))
    · exact Or.inl (Or.inr ⟨(i, a, j), hq⟩)
  have hu := eval_lifted_integer_polynomial (K := F) f x y
  have hl' := eval_linear_form (K := F) c x y
  have hDataZ := eval_eq_zero_of_dvd Φ x y hΦ
  refine ⟨A, r, S, hA, hdeg, hr, hrBound8, ?_, ?_, ?_, ?_⟩
  · intro h0
    have e := hDataZ _ hZRight
    rw [map_sub, map_mul, h0, mul_zero, zero_sub, neg_eq_zero, eval_embedded_polynomial] at e
    rw [Polynomial.coe_aeval_eq_eval]
    exact e
  · have hK : 0 < (n + 1) * (auxDegreeBound3 n + 1) ^ 2 := by positivity
    have c1 := Finset.card_union_le ((T pp ∪ T g ∪     T h) ∪
      (Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
      {(lam : F)⁻¹}
    have c2 := Finset.card_union_le (T pp ∪ T g ∪      T h)
      ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin      7)).biUnion (fun t => T (E t.1 t.2.1 t.2.2)))
    have finiteness_branch_of_auxiliary_results := Finset.card_union_le (T pp ∪ T g) (T h)
    have slotLabels := Finset.card_union_le (T pp) (T g)
    have widthFactor : ((Finset.univ : Finset (Fin 4 × Fin 7 × Fin 7)).biUnion
        (fun t => T (E t.1 t.2.1 t.2.2))).card ≤ 196   * ((n + 1) * (auxDegreeBound3 n + 1) ^ 2) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun t _ => hTcard      _ (hWBound t.1 t.2.1 t.2.2)).trans ?_
      simp
    have hPowerLower2 := hTcard _ hWp
    have hLowerBound6 := hTcard _ hNatDeg2
    have hC8Le := hTcard _ hDerivativeSpec
    rw [Finset.card_singleton] at c1
    rw [hS4, show 400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2 = 400 * ((n + 1) * (auxDegreeBound3 n + 1) ^ 2) by ring]
    omega
  · intro q hq
    simp only [hS4, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hq
    have hIndexJ : (J : ℝ) ≤ J + n := by simp
    rcases hq with (((hq | hq) | hq) | ⟨t, hq⟩) | rfl
    · exact (hPowLeT _ hWp q hq).trans hIndexJ
    · exact (hPowLeT _ hNatDeg2 q hq).trans hIndexJ
    · exact (hPowLeT _ hDerivativeSpec q hq).trans hIndexJ
    · exact (hPowLeT _ (hWBound t.1 t.2.1 t.2.2) q hq).trans hIndexJ
    · exact (height_inv_int_le_of_abs_le_two_pow n lam hLamNonneg hExtendBound).trans (by simp)
  · intro v hS hx hfv hw
    have hinv : v.valuation F (lam : F)⁻¹ ≤ 1 := hS _ (by simp [hS4])
    have hOneLeLam : v.valuation F (lam : F) = 1 := by
      have e : (lam : F) = algebraMap (𝓞 F) F (lam : 𝓞 F) := by simp
      have h1 : v.valuation F (lam : F) ≤ 1 := by
        rw [e]
        exact v.valuation_le_one _
      have h0 : (lam : F) ≠ 0 := by exact_mod_cast hLamNonneg
      have hpos : 0 < v.valuation F (lam : F) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).mpr h0
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      exact le_antisymm h1 hinv
    obtain ⟨hy, hLin2, hunit⟩ := hloc v hx hOneLeLam
    have hl := valuation_dichotomy_of_ratio_gap v s (ratio_scalar_descends c 1 x y) b hFApplied.point.2.1 hFApplied.point.1.2.1 hLin2 hunit hw
    have hB : ∀ P, (P = pp ∨ P = g ∨ P = h ∨ ∃ i a j, P = E i a j) →
        IntegralWithBoundedCoeffs n f Φ (fun q => ht q ≤ J) P →
        v.valuation F (eval ![x, y] P) ≤ v.valuation F (Polynomial.aeval x f ^ (2 * n ^ 2)) := by
      intro P hP hWP
      refine valuation_eval_le_of_monic_relation v n f Φ P x y (hPointwise22 P hWP _ (by simp) fun q hq => hS q
        (hsub P hP q hq)) hΦ hx hy hfx
    refine valuation_alpha_le_of_relations (v.valuation F) n (Polynomial.aeval x f) (eval ![x, y] pp)
      (eval ![x, y] g) (eval ![x, y] h) (eval ![x, y] A) (fun i a j => eval ![x, y] (E i a j))
      (ratio_scalar_descends c 1 x y) hfx hfv (hB pp (Or.inl rfl) hWp) (hB g (Or.inr (Or.inl rfl)) hNatDeg2)
      (hB h (Or.inr (Or.inr (Or.inl rfl))) hDerivativeSpec)
      (fun i a j => hB _ (Or.inr (Or.inr (Or.inr ⟨i, a, j, rfl⟩))) (hWBound i a j)) hl ?_ ?_ ?_ ?_ ?_
    · have e := hDataZ _ hOneLeZ
      simp only [map_sub, map_mul, map_pow, hu] at e
      exact sub_eq_zero.mp e
    · have e := hDataZ _ hZ2
      simp only [map_sub, map_mul, map_pow, map_sum, hu] at e
      linear_combination e
    · intro i a ha
      have e := hDataZ _ ((hZInv i a).1 ha).1
      simp only [map_sub, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a ha
      have e := hDataZ _ ((hZInv i a).1 ha).2
      simp only [map_sub, map_add, map_mul, map_pow, hu, hl'] at e
      linear_combination e
    · intro i a
      have e := hDataZ _ (hZInv i a).2
      simp only [map_sub, map_mul, map_pow, hu] at e
      linear_combination e

theorem monic_root_eq_neg_sum_inv_powers {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) (hy0 : y ≠ 0) :
    y = -∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i) := by
  have hm : r.natDegree ≠ 0 := by
    intro h
    rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hr.coeff_natDegree, one_mul] at hy
  have key : (∑ i ∈ Finset.range r.natDegree, r.coeff i * y⁻¹ ^ (r.natDegree - 1 - i)) *
      y ^ (r.natDegree - 1) = ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r.natDegree - 1 := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨k, hk⟩ : ∃ k, r.natDegree - 1 = k + i := ⟨r.natDegree - 1 - i, by omega⟩
    rw [hk, Nat.add_sub_cancel, mul_assoc, pow_add, ← mul_assoc (y⁻¹ ^ k), ← mul_pow,
      inv_mul_cancel₀ hy0, one_pow, one_mul]
  have hs : ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i = -y ^ r.natDegree := by
    linear_combination hy
  rw [hs] at key
  have hPowBound8 : y ^ r.natDegree = y * y ^ (r.natDegree - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hNonzero : y ^ (r.natDegree - 1) ≠ 0 := pow_ne_zero _ hy0
  rw [hPowBound8] at key
  have := mul_right_cancel₀ hNonzero (key.trans (neg_mul _ _).symm)
  rw [this, neg_neg]

theorem max_abs_mul_inv_pow_le {K : Type} [Field K] (v : AbsoluteValue K ℝ) (c y : K) (k : ℕ)
    (hy : 1 < v y) : max (v (c * y⁻¹ ^ k)) 1 ≤ max (v c) 1 := by
  have h1 : v (y⁻¹) ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hy.le
  refine max_le_max ?_ le_rfl
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_right (v.nonneg c) (pow_le_one₀ (v.nonneg _) h1)

theorem natDegree_pos_of_monic_root {K : Type} [Field K] (r : Polynomial K) (hr : r.Monic) (y : K)
    (hy : r.eval y = 0) : 0 < r.natDegree := by
  rcases Nat.eq_zero_or_pos r.natDegree with h | h
  · rw [hr.natDegree_eq_zero.mp h] at hy
    simp at hy
  · exact h

theorem abs_monic_root_le_coeff_product {K : Type} [Field K] (v : AbsoluteValue K ℝ) (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ((Finset.range r.natDegree).card : ℝ) *
      ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  have hm := natDegree_pos_of_monic_root r hr y hy
  have hNonzero : (Finset.range r.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    have h1 : (1 : ℝ) ≤ ((Finset.range r.natDegree).card : ℝ) := by
      rw [Finset.card_range]
      exact_mod_cast hm
    have h2 : (1 : ℝ) ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    nlinarith
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [monic_root_eq_neg_sum_inv_powers r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le v hNonzero _).trans ?_
    gcongr _ * ∏ i ∈ _, ?_ with i hi
    exact max_abs_mul_inv_pow_le v _ y _ h

theorem nonarch_monic_root_le_coeff_product {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (hWitness : IsNonarchimedean v) (r : Polynomial K) (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    max (v y) 1 ≤ ∏ i ∈ Finset.range r.natDegree, max (v (r.coeff i)) 1 := by
  by_cases h : v y ≤ 1
  · rw [max_eq_right h]
    exact Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  · push Not at h
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      linarith
    rw [monic_root_eq_neg_sum_inv_powers r hr y hy hy0, map_neg_eq_map]
    refine (Finset.max_abv_sum_one_le_of_isNonarchimedean hWitness _ _).trans ?_
    gcongr ∏ i ∈ _, ?_ with i hi
    exact max_abs_mul_inv_pow_le v _ y _ h

open AdmissibleAbsValues in
theorem mulHeight_monic_root_le {K : Type} [Field K] [AdmissibleAbsValues K] (r : Polynomial K)
    (hr : r.Monic) (y : K) (hy : r.eval y = 0) :
    mulHeight₁ y ≤ ((Finset.range r.natDegree).card : ℝ) ^ (totalWeight K) *
      ∏ i ∈ Finset.range r.natDegree, mulHeight₁ (r.coeff i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun _ _ ↦
      abs_monic_root_le_coeff_product _ r hr y hy
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <|
      fun v ↦ nonarch_monic_root_le_coeff_product _ (isNonarchimedean _ v.prop) r hr y hy

theorem coeff_embedded_polynomial {K : Type} [Field K] (r : Polynomial K) (i : ℕ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r).coeff (Finsupp.single 0 i) =
      r.coeff i := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have hNonzero : ¬ Finsupp.single (0 : Fin 2) k = Finsupp.single 0 i :=
      fun h => hk (Finsupp.single_injective 0 h)
    simp [hNonzero]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem degree_add_mul_le_cube (d D J : ℕ) (hd : 1 ≤ d) (hDLeMul : d ≤ D) : d + d * J ≤ (J + D) ^ 3 := by
  have h1 : d + d * J ≤ D * (J + D) := by nlinarith
  have h2 : D * (J + D) ≤ (J + D) * (J + D) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (J + D) * (J + D) ≤ (J + D) ^ 3 := by
    have : 1 ≤ J + D := by omega
    calc (J + D) * (J + D) = (J + D) ^ 2 * 1 := by ring
      _ ≤ (J + D) ^ 2 * (J + D) := Nat.mul_le_mul_left _ this
      _ = (J + D) ^ 3 := by ring
  omega

theorem height_monic_root_le_cube {F : Type} [Field F] [NumberField F] (n J : ℕ) (r : Polynomial F) (x : F)
    (hr : r.Monic) (hValid : withinBounds n F (fun q => ht q ≤ J) (Polynomial.aeval (X 0) r))
    (hx : Polynomial.aeval x r = 0) : ht x ≤ (J + auxDegreeBound3 n) ^ 3 := by
  have hy : r.eval x = 0 := by simpa using hx
  have hdNonneg : 0 < r.natDegree := natDegree_pos_of_monic_root r hr x hy
  have hDLeMul : r.natDegree ≤ auxDegreeBound3 n := by
    have hmem : Finsupp.single (0 : Fin 2) r.natDegree ∈
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F) r).support := by
      rw [MvPolynomial.mem_support_iff, coeff_embedded_polynomial, hr.coeff_natDegree]
      exact one_ne_zero
    have h := MvPolynomial.le_totalDegree hmem
    simp only [Finsupp.sum_single_index] at h
    exact h.trans hValid.1
  have hN : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hIndexJ : ∀ i, logHeight₁ (r.coeff i) ≤ J * finrank ℚ F := by
    intro i
    have h := hValid.2 (Finsupp.single 0 i)
    rw [coeff_embedded_polynomial] at h
    unfold ht at h
    rwa [div_le_iff₀ hN] at h
  have hm := mulHeight_monic_root_le r hr x hy
  rw [Finset.card_range, NumberField.totalWeight_eq_finrank] at hm
  have hlog : logHeight₁ x ≤ finrank ℚ F * Real.log r.natDegree +
      ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) := by
    have hpd : (0 : ℝ) < r.natDegree := by exact_mod_cast hdNonneg
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (Height.mulHeight₁_pos _) hm).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Height.mulHeight₁_ne_zero _), Real.log_pow, Real.log_prod (fun i _ =>
      Height.mulHeight₁_ne_zero _)]
    simp [Height.logHeight₁_eq_log_mulHeight₁]
  have hsum : ∑ i ∈ Finset.range r.natDegree, logHeight₁ (r.coeff i) ≤
      r.natDegree * (J * finrank ℚ F) := by
    refine (Finset.sum_le_sum fun i _ => hIndexJ i).trans (le_of_eq ?_)
    simp
  have hLogDegree : Real.log r.natDegree ≤ r.natDegree := Real.log_le_self (by positivity)
  have hEstimate20 := degree_add_mul_le_cube r.natDegree (auxDegreeBound3 n) J hdNonneg hDLeMul
  have hNormProd : ((r.natDegree : ℕ) : ℝ) + r.natDegree * J ≤ ((J + auxDegreeBound3 n : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hEstimate20
  unfold ht
  rw [div_le_iff₀ hN]
  push_cast at hNormProd
  nlinarith

theorem log_norm_mul_le_posLog_inv {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (α : F) (hα : α ≠ 0) (k : ℕ) (hWitness : v.valuation F α ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v α⁻¹) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := WithZeroMulInt.toNNReal_strictMono hN
  have h1 : FinitePlace.mk v α ≤ ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have h2 := hmono.monotone hWitness
    have h3 : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (-(k : ℤ))) =
        (Ideal.absNorm v.asIdeal : NNReal) ^ (-(k : ℤ)) := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      rw [WithZero.toAdd_unzero_eq_log, WithZero.log_exp]
    rw [h3] at h2
    exact_mod_cast h2
  have hpos : 0 < FinitePlace.mk v α := (FinitePlace.pos_iff).mpr hα
  have hNPos : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by
    have : (1 : ℝ) < ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) := by exact_mod_cast hN
    linarith
  have h4 : Real.log (FinitePlace.mk v α) ≤ -((k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
    have := Real.log_le_log hpos h1
    rw [Real.log_zpow] at this
    push_cast at this ⊢
    linarith
  rw [map_inv₀]
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log (FinitePlace.mk v α)⁻¹ := by
        rw [Real.log_inv]; linarith
    _ ≤ Real.posLog (FinitePlace.mk v α)⁻¹ := by rw [Real.posLog_apply]; exact le_max_right _ _

theorem mul_count_small_le_logHeight {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (α : F) (hα : α ≠ 0) (k : ℕ) :
    k * primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) =>
      R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))) ≤ logHeight₁ α := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.posLog (FinitePlace.mk v α⁻¹) with hg
  have hgNonneg : ∀ v, 0 ≤ g v := fun v => Real.posLog_nonneg
  have hFiniteSupport6 : (Function.support g).Finite := by
    have hfin : (Function.mulSupport fun w : FinitePlace F => w α⁻¹).Finite :=
      FinitePlace.hasFiniteMulSupport (inv_ne_zero hα)
    refine (hfin.preimage (f := FinitePlace.mk)
      (fun a _ b _ h => FinitePlace.mk_eq_iff.mp h)).subset ?_
    intro v hWitness
    simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hWitness ⊢
    intro h1
    apply hWitness
    show Real.posLog (FinitePlace.mk v α⁻¹) = 0
    rw [h1, Real.posLog_one]
  have hHeightBound37 : ∑ᶠ v, g v ≤ logHeight₁ α := by
    rw [← logHeight₁_inv α, NumberField.logHeight₁_eq]
    have h1 : ∑ᶠ v, g v = ∑ᶠ w : FinitePlace F, Real.posLog (w α⁻¹) :=
      finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
        (f := fun w : FinitePlace F => Real.posLog (w α⁻¹))
    rw [h1]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ α
  have hsub : {v | R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))} ⊆ Function.support g := by
    rintro v ⟨-, hWitness⟩
    have h1 := log_norm_mul_le_posLog_inv v α hα k hWitness
    have h2 : 0 < (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
      apply mul_pos (by exact_mod_cast hk)
      apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact (lt_of_lt_of_le h2 h1).ne'
  have hsfin := hFiniteSupport6.subset hsub
  have hsum : ∑ᶠ v, g v = ∑ v ∈ hFiniteSupport6.toFinset, g v :=
    finsum_eq_sum_of_support_subset g (by simp)
  unfold primeLogNormSum
  rw [show (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : R v ∧ v.valuation F α ≤ WithZero.exp (-(k : ℤ))),
      Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ hsfin.toFinset, Real.log (Ideal.absNorm v.asIdeal) from
    finsum_mem_eq_finite_toFinset_sum _ hsfin, Finset.mul_sum]
  calc ∑ v ∈ hsfin.toFinset, (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hsfin.toFinset, g v :=
        Finset.sum_le_sum fun v hWitness =>
          log_norm_mul_le_posLog_inv v α hα k ((Set.Finite.mem_toFinset _).mp hWitness).2
    _ ≤ ∑ v ∈ hFiniteSupport6.toFinset, g v :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun v hWitness => (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hWitness)))
          (fun v _ _ => hgNonneg v)
    _ ≤ logHeight₁ α := hsum ▸ hHeightBound37

theorem inv_le_exp_neg_one_iff (a : WithZero (Multiplicative ℤ)) (ha : a ≠ 0) :
    a⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ↔ 1 < a := by
  rw [← WithZero.exp_log ha, ← WithZero.exp_neg, ← WithZero.exp_zero (M := ℤ),
    WithZero.exp_le_exp, WithZero.exp_lt_exp]
  omega

theorem count_mono_of_finite {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    primeLogNormSum P ≤ primeLogNormSum Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v hWitness => h v hWitness
  unfold primeLogNormSum
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Set.Finite.toFinset_subset_toFinset.mpr fun v hWitness => h v hWitness)
    fun v _ _ => Real.log_natCast_nonneg _

theorem count_union_le {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    primeLogNormSum (fun v => P v ∨ Q v) ≤ primeLogNormSum P + primeLogNormSum Q := by
  have e := finsum_mem_union_inter (f := fun v : HeightOneSpectrum (𝓞 F) =>
    Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  unfold primeLogNormSum
  exact (le_add_of_nonneg_right h0).trans e.le

theorem count_finset_exists_le_sum {F : Type} [Field F] [NumberField F]
    (P : F → HeightOneSpectrum (𝓞 F) → Prop) (S : Finset F)
    (hP : ∀ q ∈ S, {v | P q v}.Finite) :
    primeLogNormSum (fun v => ∃ q ∈ S, P q v) ≤ ∑ q ∈ S, primeLogNormSum (P q) := by
  induction S using Finset.induction_on with
  | empty => unfold primeLogNormSum; simp
  | insert a S ha ih =>
    have e : (fun v => ∃ q ∈ insert a S, P q v) = fun v => P a v ∨ ∃ q ∈ S, P q v := by
      funext v; simp only [Finset.exists_mem_insert]
    have hS : {v | ∃ q ∈ S, P q v}.Finite :=
      (Set.Finite.biUnion S.finite_toSet fun q hq => hP q (Finset.mem_insert_of_mem hq)).subset
        fun v ⟨q, hq, hWitness⟩ => Set.mem_biUnion (Finset.mem_coe.mpr hq) hWitness
    rw [e, Finset.sum_insert ha]
    exact (count_union_le _ _ (hP a (Finset.mem_insert_self a S)) hS).trans
      (add_le_add le_rfl (ih fun q hq => hP q (Finset.mem_insert_of_mem hq)))

theorem count_poles_le_logHeight {F : Type} [Field F] [NumberField F]
    (R : HeightOneSpectrum (𝓞 F) → Prop) (q : F) :
    primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) ≤ logHeight₁ q := by
  by_cases hq : q = 0
  · subst hq
    have h0 : primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F (0 : F)) = 0 := by
      unfold primeLogNormSum; simp
    rw [h0, logHeight₁_eq_log_mulHeight₁]
    exact Real.log_nonneg (one_le_mulHeight₁ _)
  · have hH := mul_count_small_le_logHeight R q⁻¹ (inv_ne_zero hq) 1
    rw [logHeight₁_inv] at hH
    have e : (fun v : HeightOneSpectrum (𝓞 F) =>
        R v ∧ v.valuation F q⁻¹ ≤ WithZero.exp (-((1 : ℕ) : ℤ))) =
        fun v => R v ∧ 1 < v.valuation F q := by
      funext v
      rw [map_inv₀, inv_le_exp_neg_one_iff _ ((Valuation.ne_zero_iff _).mpr hq)]
    rw [e, Nat.cast_one, one_mul] at hH
    exact hH

theorem count_poles_and_ratio_gaps_le {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    (S : Finset F) (s : Fin 4 → F) :
    primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q) ≤
      ∑ q ∈ S, logHeight₁ q ∧
    ((∀ i, s i ≠ 0) → primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ i j,
      (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
        WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)) ≤ smallOrderCount s) := by
  refine ⟨?_, fun hs => ?_⟩
  · calc primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ ∃ q ∈ S, 1 < v.valuation F q)
          = primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => ∃ q ∈ S, R v ∧ 1 < v.valuation F q) := by
            congr 1; funext v; apply propext; constructor
            · rintro ⟨hR, q, hq, h⟩; exact ⟨q, hq, hR, h⟩
            · rintro ⟨q, hq, hR, h⟩; exact ⟨hR, q, hq, h⟩
      _ ≤ ∑ q ∈ S, primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => R v ∧ 1 < v.valuation F q) :=
            count_finset_exists_le_sum (fun q v => R v ∧ 1 < v.valuation F q) S fun q _ =>
              (HeightOneSpectrum.Support.finite (𝓞 F) q).subset fun v h => h.2
      _ ≤ ∑ q ∈ S, logHeight₁ q := Finset.sum_le_sum fun q _ => count_poles_le_logHeight R q
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i j,
        (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
          WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)}.Finite := by
      refine (Set.finite_iUnion fun i : Fin 4 => Set.finite_iUnion fun j : Fin 4 =>
        HeightOneSpectrum.Support.finite (𝓞 F) (s j / s i)).subset ?_
      rintro v ⟨i, j, -, hlt, -⟩
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      show 1 < v.valuation F (s j / s i)
      exact ((v.valuation F).one_lt_val_iff (div_ne_zero (hs j) (hs i))).mpr (by rwa [inv_div])
    unfold smallOrderCount
    exact count_mono_of_finite _ _ hfin fun v h => h.2

theorem count_eq_finsum_indicator {F : Type} [Field F] [NumberField F] (R : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred R] :
    primeLogNormSum R = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      if R v then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold primeLogNormSum
  exact finsum_congr fun v => finsum_eq_if

theorem finite_poles_or_zeros {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x ∨ v.valuation F z < 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset ?_
  intro v hWitness
  rcases hWitness with h | h
  · exact Or.inl h
  · right
    show 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    have h0 : v.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
    exact one_lt_inv₀ (zero_lt_iff.mpr h0) |>.mpr h

theorem count_poles_or_zeros_le_four_parts {F : Type} [Field F] [NumberField F] (x z : F) (hz : z ≠ 0)
    (Q₁ Q₂ Q₃ Q₄ : HeightOneSpectrum (𝓞 F) → Prop)
    (h : ∀ v, (1 < v.valuation F x ∨ v.valuation F z < 1) → Q₁ v ∨ Q₂ v ∨ Q₃ v ∨ Q₄ v) :
    primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨ v.valuation F z < 1) ≤
      primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₁ v) +
      primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₂ v) +
      primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₃ v) +
      primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q₄ v) := by
  classical
  have hfin := finite_poles_or_zeros x z hz
  simp only [count_eq_finsum_indicator]
  have hsupp : ∀ g : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, ¬ (1 < v.valuation F x ∨ v.valuation F z < 1) → g v = 0) →
      (Function.support g).Finite := fun g hg =>
    hfin.subset fun v hWitness => by
      by_contra hn
      exact hWitness (hg v hn)
  have hQ : ∀ Q : HeightOneSpectrum (𝓞 F) → Prop, (Function.support fun v =>
      if (1 < v.valuation F x ∨ v.valuation F z < 1) ∧ Q v then
        Real.log (Ideal.absNorm v.asIdeal) else 0).Finite := fun Q =>
    hsupp _ fun v hWitness => if_neg fun h => hWitness h.1
  have hPairAux11 := ((hQ Q₁).union (hQ Q₂)).subset (Function.support_add _ _)
  have hSupportTriple := (hPairAux11.union (hQ Q₃)).subset (Function.support_add _ _)
  have hSupportQuad := (hSupportTriple.union (hQ Q₄)).subset (Function.support_add _ _)
  have e1 := finsum_add_distrib (hQ Q₁) (hQ Q₂)
  have e2 := finsum_add_distrib hPairAux11 (hQ Q₃)
  have e3 := finsum_add_distrib hSupportTriple (hQ Q₄)
  beta_reduce at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  refine finsum_le_finsum (hsupp _ fun v hWitness => if_neg hWitness) hSupportQuad ?_
  intro v
  have hL : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  by_cases hWitness : 1 < v.valuation F x ∨ v.valuation F z < 1
  · rcases h v hWitness with h1 | h1 | h1 | h1 <;> simp only [hWitness, true_and] <;>
      split_ifs <;> first | contradiction | linarith
  · simp only [hWitness, false_and, ite_false]
    norm_num

theorem mulHeight_le_of_local_bounds3 {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    (t : K) (s : Finset ι) (u : ι → K) (C : ℝ) (hC : 0 ≤ C)
    (hSup4 : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K),
      max (v t) 1 ≤ C * ∏ i ∈ s, max (v (u i)) 1)
    (hnon : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      max (v t) 1 ≤ ∏ i ∈ s, max (v (u i)) 1) :
    Height.mulHeight₁ t ≤ C ^ Height.totalWeight K * ∏ i ∈ s, Height.mulHeight₁ (u i) := by
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v hWitness ↦ hSup4 v hWitness
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by positivity) (by fun_prop)
      fun v ↦ hnon v.1 v.2

theorem abs_int_cast_le {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ |(z : ℝ)| := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using v.apply_nat_le_self k
  · simpa using v.apply_nat_le_self k

theorem nonarch_abs_int_cast_le_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hWitness : IsNonarchimedean v) (z : ℤ) : v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (by simp) hWitness

theorem nonarch_abs_sum_le2 {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hWitness : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (g : ι → K) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B :=
  (IsNonarchimedean.apply_sum_le hWitness).trans (Real.iSup_le (fun i ↦ h i.1 i.2) hB)

theorem exponent_sum_le_totalDegree2 {R : Type*} [CommSemiring R] (A : MvPolynomial (Fin 2) R)
    (m : Fin 2 →₀ ℕ) (hm : m ∈ A.support) : m 0 + m 1 ≤ A.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

theorem card_support_le_square_of_degree {R : Type*} [CommSemiring R] (K : ℕ) (A : MvPolynomial (Fin 2) R)
    (hdeg : A.totalDegree ≤ K) : A.support.card ≤ (K + 1) ^ 2 := by
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ (m 0, m 1)) (A.support : Set (Fin 2 →₀ ℕ)) := by
    intro m _ m' _ h
    have h0 : m 0 = m' 0 := congrArg Prod.fst h
    have h1 : m 1 = m' 1 := congrArg Prod.snd h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  calc A.support.card ≤ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun m hm ↦ by
          have h := exponent_sum_le_totalDegree2 A m hm
          simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          omega) hinj
    _ = (K + 1) ^ 2 := by simp [sq]

theorem abs_monomial_le_of_large_y {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) (M : ℝ)
    (D a b : ℕ) (hM : 1 ≤ M) (hx : v x ≤ M) (hy : M < v y) (hdeg : a + b ≤ D)
    (h1 : b + 1 ≤ D) : v (x ^ a * y ^ b) ≤ M * v y ^ (D - 1) := by
  rw [map_mul, map_pow, map_pow]
  have hy1 : 1 ≤ v y := hM.trans hy.le
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · rw [h0, pow_zero, one_mul]
    calc v y ^ b ≤ v y ^ (D - 1) := pow_le_pow_right₀ hy1 (by omega)
      _ ≤ M * v y ^ (D - 1) := le_mul_of_one_le_left (by positivity) hM
  · calc v x ^ a * v y ^ b ≤ M ^ a * v y ^ b := by gcongr
      _ = M * (M ^ (a - 1) * v y ^ b) := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ M * (v y ^ (a - 1) * v y ^ b) := by gcongr
      _ = M * v y ^ (a - 1 + b) := by rw [pow_add]
      _ ≤ M * v y ^ (D - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)

theorem aeval_fin_two_eq_support_sum {K : Type*} [Field K] (Ψ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    aeval ![x, y] Ψ = ∑ m ∈ Ψ.support, (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

theorem coeff_top_at_totalDegree (Ψ : MvPolynomial (Fin 2) ℤ) :
    (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
  rw [top, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  set D := Ψ.totalDegree
  have hPointwise : ∀ d : Fin 2 →₀ ℕ, (algebraMap ℤ (Polynomial ℚ)
      ((homogeneousComponent D Ψ).coeff d) *
        ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i ^ d i).coeff D =
      if d 1 = D then ((homogeneousComponent D Ψ).coeff d : ℚ) else 0 := by
    intro d
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    rw [show algebraMap ℤ (Polynomial ℚ) ((homogeneousComponent D Ψ).coeff d) =
      Polynomial.C (((homogeneousComponent D Ψ).coeff d : ℤ) : ℚ) by simp,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  simp only [hPointwise]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hs : ∀ d ∈ (homogeneousComponent D Ψ).support, d 1 = D → d = Finsupp.single 1 D := by
    intro d hd h1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with hdeg
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hd
  rw [Finset.sum_eq_single (Finsupp.single 1 D)]
  · rw [MvPolynomial.coeff_homogeneousComponent]
    simp [Finsupp.degree_eq_sum]
  · intro d hd hNonzero
    rw [Finset.mem_filter] at hd
    exact absurd (hs d hd.1 hd.2) hNonzero
  · intro h
    rw [Finset.mem_filter, not_and] at h
    by_cases hm : Finsupp.single 1 D ∈ (homogeneousComponent D Ψ).support
    · exact absurd (by simp) (h hm)
    · rw [MvPolynomial.notMem_support_iff] at hm
      rw [hm]
      simp

theorem frame_pure_y_coeff_ne_zero {K : Type} [Field K] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → K) (b x y : K) (hF : Frame n Ψ c s b x y) :
    Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by
  intro h0
  have htop := coeff_top_at_totalDegree Ψ
  rw [h0, Int.cast_zero] at htop
  have hEstimate20 := hF.inf.1
  by_cases ht : top Ψ = 0
  · rw [ht, Polynomial.natDegree_zero] at hEstimate20
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hEstimate20.symm
    have hZeroAux : Ψ.coeff 0 = 0 := by
      rw [← hEstimate20, Finsupp.single_zero] at h0
      exact h0
    rw [hZeroAux, map_zero] at hC
    have hirr := hF.exists_torsion_mul_eval_ne_zero
    rw [hC, map_zero] at hirr
    exact not_irreducible_zero hirr
  · have hl := Polynomial.leadingCoeff_ne_zero.mpr ht
    rw [Polynomial.leadingCoeff, hEstimate20, htop] at hl
    exact hl rfl

theorem abs_y_le_of_curve_equation {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (hWitness : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (hSize21 : Ψ.totalDegree ≤ n) (x y : K)
    (hLamBound : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0) :
    max (v y) 1 ≤ (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e * max (v x) 1 *
      max (v (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹) 1 := by
  set D := Ψ.totalDegree with hD
  set M := max (v x) 1 with hMDef
  set S : ℝ := (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ e with hS4
  have hM1 : 1 ≤ M := le_max_right _ _
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS1 : 1 ≤ S := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have hLBound2 : 1 ≤ max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := le_max_right _ _
  have hMaxValLe : M ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
    calc M = 1 * M * 1 := by ring
      _ ≤ _ := by gcongr
  by_cases hyAux4 : v y ≤ M
  · exact max_le (hyAux4.trans hMaxValLe) (hM1.trans hMaxValLe)
  push Not at hyAux4
  have hy1 : 1 ≤ v y := hM1.trans hyAux4.le
  have hmem : Finsupp.single (1 : Fin 2) D ∈ Ψ.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    apply hLamBound
    rw [h, Int.cast_zero]
  rw [aeval_fin_two_eq_support_sum, ← Finset.add_sum_erase _ _ hmem] at hΨ
  simp only [Finsupp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    pow_zero, one_mul] at hΨ
  have hT : ∀ m ∈ Ψ.support.erase (Finsupp.single 1 D), m 0 + m 1 ≤ D ∧ m 1 + 1 ≤ D := by
    intro m hm
    have hNonzero := Finset.ne_of_mem_erase hm
    have hdeg := exponent_sum_le_totalDegree2 Ψ m (Finset.mem_of_mem_erase hm)
    refine ⟨hdeg, ?_⟩
    by_contra hlt
    apply hNonzero
    ext i
    fin_cases i <;> simp <;> omega
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hR : ∑ m ∈ Ψ.support.erase (Finsupp.single 1 D),
        (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ absurd (hT m hm).2 (by omega)
    rw [hR, add_zero, show D = 0 by omega, pow_zero, mul_one] at hΨ
    exact hLamBound (by rw [show D = 0 by omega]; exact hΨ)
  have hcard : ((Ψ.support.erase (Finsupp.single 1 D)).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have h1 := Finset.card_erase_le (s := Ψ.support) (a := Finsupp.single 1 D)
    have h2 := card_support_le_square_of_degree n Ψ hSize21
    exact_mod_cast h1.trans h2
  have hR : v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1))
      ≤ S * (M * v y ^ (D - 1)) := by
    have hB : 0 ≤ (2 ^ n : ℝ) ^ e * (M * v y ^ (D - 1)) := by positivity
    refine (hWitness _ _ _ hB fun m hm ↦ ?_).trans ?_
    · rw [map_mul]
      exact mul_le_mul (hc m) (abs_monomial_le_of_large_y v x y M D _ _ hM1 (le_max_left _ _) hyAux4
        (hT m hm).1 (hT m hm).2) (by positivity) (by positivity)
    · rw [hS4, mul_pow, ← mul_assoc]
      gcongr
  have hLamNonneg : 0 < v (Ψ.coeff (Finsupp.single 1 D) : K) := v.pos hLamBound
  have heq : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ^ D =
      v (∑ m ∈ Ψ.support.erase (Finsupp.single 1 D), (Ψ.coeff m : K) * (x ^ m 0 * y ^ m 1)) := by
    rw [← map_pow, ← map_mul, eq_neg_of_add_eq_zero_left hΨ, AbsoluteValue.map_neg]
  have hDivisor : v y ^ D = v y * v y ^ (D - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < v y ^ (D - 1) := by positivity
  have key : v (Ψ.coeff (Finsupp.single 1 D) : K) * v y ≤ S * M := by
    have h := heq ▸ hR
    rw [hDivisor] at h
    nlinarith
  have hinv : v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹ = (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ :=
    map_inv₀ v _
  rw [max_eq_left hy1]
  calc v y = (v (Ψ.coeff (Finsupp.single 1 D) : K) * v y) *
        (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by field_simp
    _ ≤ S * M * (v (Ψ.coeff (Finsupp.single 1 D) : K))⁻¹ := by gcongr
    _ ≤ S * M * max (v (Ψ.coeff (Finsupp.single 1 D) : K)⁻¹) 1 := by
        rw [hinv]
        gcongr
        exact le_max_left _ _

theorem abs_eval_le_coeff_product {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e : ℕ)
    (hWitness : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (A : MvPolynomial (Fin 2) K) (x y : K) :
    max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e *
      (∏ m ∈ A.support, max (v (A.coeff m)) 1) * max (max (v x) (v y)) 1 ^ A.totalDegree := by
  set N := max (max (v x) (v y)) 1 with hNSpec
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1 with hPEq
  have hN1 : 1 ≤ N := le_max_right _ _
  have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hc0 : (0 : ℝ) ≤ A.support.card := Nat.cast_nonneg _
  have hc1 : 1 ≤ ((A.support.card : ℝ) + 1) ^ e := one_le_pow₀ (by linarith)
  have hB : 0 ≤ P * N ^ A.totalDegree := by positivity
  have hsum : v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := by
    rw [MvPolynomial.eval_eq']
    refine hWitness _ _ _ hB fun m hm ↦ ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, map_mul, map_pow, map_pow]
    have hdeg := exponent_sum_le_totalDegree2 A m hm
    have hxFamily : v x ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hClosed3 : v y ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    calc v (A.coeff m) * (v x ^ m 0 * v y ^ m 1) ≤ P * (N ^ m 0 * N ^ m 1) := by
          gcongr
          exact Finset.le_prod_max_one hm fun m ↦ v (A.coeff m)
      _ = P * N ^ (m 0 + m 1) := by rw [pow_add]
      _ ≤ P * N ^ A.totalDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hdeg) (by positivity)
  refine max_le ?_ ?_
  · calc v (eval ![x, y] A) ≤ (A.support.card : ℝ) ^ e * (P * N ^ A.totalDegree) := hsum
      _ ≤ ((A.support.card : ℝ) + 1) ^ e * (P * N ^ A.totalDegree) := by
          gcongr
          linarith
      _ = _ := by ring
  · calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by
          gcongr
          exact one_le_pow₀ hN1

theorem max_one_pow_eq_max_pow_one (a : ℝ) (ha : 0 ≤ a) (k : ℕ) : max a 1 ^ k = max (a ^ k) 1 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ ha h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

theorem abs_eval_le_of_curve_equation {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (e n : ℕ)
    (hWitness : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → K) (B : ℝ), 0 ≤ B →
      (∀ i ∈ s, v (g i) ≤ B) → v (∑ i ∈ s, g i) ≤ (s.card : ℝ) ^ e * B)
    (Ψ : MvPolynomial (Fin 2) ℤ) (hc : ∀ m, v (Ψ.coeff m : K) ≤ (2 ^ n : ℝ) ^ e)
    (hSize21 : Ψ.totalDegree ≤ n) (x y : K)
    (hLamBound : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K) ≠ 0) (hΨ : aeval ![x, y] Ψ = 0)
    (A : MvPolynomial (Fin 2) K) :
    max (v (eval ![x, y] A)) 1 ≤ (((A.support.card : ℝ) + 1) *
        (((n : ℝ) + 1) ^ 2 * 2 ^ n) ^ A.totalDegree) ^ e *
      (max (v (x ^ A.totalDegree)) 1 *
        (max (v ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹ ^ A.totalDegree)) 1 *
          ∏ m ∈ A.support, max (v (A.coeff m)) 1)) := by
  set k := A.totalDegree
  set w : K := (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : K)⁻¹
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n
  set P := ∏ m ∈ A.support, max (v (A.coeff m)) 1
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT1 : 1 ≤ T ^ e := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num)))
  have hy := abs_y_le_of_curve_equation v e n hWitness Ψ hc hSize21 x y hLamBound hΨ
  have hN : max (max (v x) (v y)) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
    have hM1 : 1 ≤ max (v x) 1 := le_max_right _ _
    have hLBound2 : 1 ≤ max (v w) 1 := le_max_right _ _
    have hMaxValLe : max (v x) 1 ≤ T ^ e * max (v x) 1 * max (v w) 1 := by
      calc max (v x) 1 = 1 * max (v x) 1 * 1 := by ring
        _ ≤ _ := by gcongr
    refine max_le (max_le ((le_max_left _ _).trans hMaxValLe) ((le_max_left _ _).trans hy)) ?_
    exact hM1.trans hMaxValLe
  have hloc := abs_eval_le_coeff_product v e hWitness A x y
  have hP1 : 0 ≤ P := by positivity
  calc max (v (eval ![x, y] A)) 1 ≤ ((A.support.card : ℝ) + 1) ^ e * P *
        max (max (v x) (v y)) 1 ^ k := hloc
    _ ≤ ((A.support.card : ℝ) + 1) ^ e * P * (T ^ e * max (v x) 1 * max (v w) 1) ^ k := by
        gcongr
    _ = (((A.support.card : ℝ) + 1) * T ^ k) ^ e *
        (max (v x) 1 ^ k * (max (v w) 1 ^ k * P)) := by
        have h1 : (((A.support.card : ℝ) + 1) * T ^ k) ^ e =
            ((A.support.card : ℝ) + 1) ^ e * T ^ (e * k) := by
          rw [mul_pow, ← pow_mul, mul_comm k e]
        have h2 : (T ^ e * max (v x) 1 * max (v w) 1) ^ k =
            T ^ (e * k) * max (v x) 1 ^ k * max (v w) 1 ^ k := by
          rw [mul_pow, mul_pow, ← pow_mul]
        rw [h1, h2]
        ring
    _ = _ := by
        rw [max_one_pow_eq_max_pow_one _ (v.nonneg x), max_one_pow_eq_max_pow_one _ (v.nonneg w), ← map_pow,
          ← map_pow]

theorem mulHeight_int_cast_le {K : Type*} [Field K] [Height.AdmissibleAbsValues K] (z : ℤ)
    (hz : z ≠ 0) : Height.mulHeight₁ (z : K) ≤ |(z : ℝ)| ^ Height.totalWeight K := by
  have hLt : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have h := mulHeight_le_of_local_bounds3 (z : K) (∅ : Finset Unit) (fun _ ↦ 0) |(z : ℝ)| (abs_nonneg _)
    (fun v _ ↦ by
      rw [Finset.prod_empty, mul_one]
      exact max_le (abs_int_cast_le v z) hLt)
    (fun v hWitness ↦ by
      rw [Finset.prod_empty]
      exact max_le (nonarch_abs_int_cast_le_one v (Height.AdmissibleAbsValues.isNonarchimedean v hWitness) z)
        le_rfl)
  simpa using h

theorem logHeight_eval_le_of_frame {F : Type} [Field F] [NumberField F] (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (c : Fin 4 → Fin 3 → ℤ) (s : Fin 4 → F) (b x y : F) (hF : Frame n Ψ c s b x y) (J : ℕ)
    (A : MvPolynomial (Fin 2) F) (hA : withinBounds n F (fun q => ht q ≤ J) A) :
    logHeight₁ (eval ![x, y] A) ≤
      A.totalDegree * logHeight₁ x + finrank ℚ F * ((auxDegreeBound3 n + 1) ^ 2 * (J + 2 * n + 2)) := by
  classical
  set k := A.totalDegree with hk
  set d := finrank ℚ F with hd
  have hdNonneg : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hSlotAdd : Height.totalWeight F = d := NumberField.totalWeight_eq_finrank F
  have hPolyAux10 := frame_pure_y_coeff_ne_zero n Ψ c s b x y hF
  set leadingCoeff3 := Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) with hLeadingCoeffDef
  have hLamBound : (leadingCoeff3 : F) ≠ 0 := Int.cast_ne_zero.mpr hPolyAux10
  have hΨ := hF.point.2.2
  have hSize21 := hF.size.1.1
  have hCoeffBound : ∀ m, |(Ψ.coeff m : ℝ)| ≤ 2 ^ n := by
    intro m
    by_cases hm : m ∈ Ψ.support
    · have h1 : (Ψ.coeff m).natAbs ≤ 2 ^ n :=
        (Finset.single_le_sum (f := fun a ↦ (Ψ.coeff a).natAbs) (fun _ _ ↦ Nat.zero_le _)
          hm).trans hF.size.1.2
      have h2 : ((Ψ.coeff m).natAbs : ℝ) = |(Ψ.coeff m : ℝ)| := by simp
      rw [← h2]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp
  set T : ℝ := ((n : ℝ) + 1) ^ 2 * 2 ^ n with hT
  set C : ℝ := ((A.support.card : ℝ) + 1) * T ^ k with hC
  have hCNonneg : 0 ≤ C := by positivity
  let u : Option (Option (Fin 2 →₀ ℕ)) → F := fun o ↦
    Option.elim o (x ^ k) fun o' ↦ Option.elim o' ((leadingCoeff3 : F)⁻¹ ^ k) A.coeff
  have hProdBound : ∀ f : F → ℝ, ∏ i ∈ Finset.insertNone (Finset.insertNone A.support), f (u i) =
      f (x ^ k) * (f ((leadingCoeff3 : F)⁻¹ ^ k) * ∏ m ∈ A.support, f (A.coeff m)) := by
    intro f
    simp [Finset.prod_insertNone, u]
  have hMainBound := mulHeight_le_of_local_bounds3 (eval ![x, y] A) (Finset.insertNone (Finset.insertNone A.support))
    u C hCNonneg
    (fun v _ ↦ by
      rw [hProdBound (fun t ↦ max (v t) 1)]
      have h := abs_eval_le_of_curve_equation v 1 n
        (fun s g B hB h ↦ by
          rw [pow_one]
          calc v (∑ i ∈ s, g i) ≤ ∑ i ∈ s, v (g i) := v.sum_le _ _
            _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
            _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul])
        Ψ (fun m ↦ by rw [pow_one]; exact (abs_int_cast_le v _).trans (hCoeffBound m))
        hSize21 x y hLamBound hΨ A
      rwa [pow_one] at h)
    (fun v hWitness ↦ by
      rw [hProdBound (fun t ↦ max (v t) 1)]
      have hna := Height.AdmissibleAbsValues.isNonarchimedean v hWitness
      have h := abs_eval_le_of_curve_equation v 0 n
        (fun s g B hB h ↦ by
          rw [pow_zero, one_mul]
          exact nonarch_abs_sum_le2 v hna s g B hB h)
        Ψ (fun m ↦ by rw [pow_zero]; exact nonarch_abs_int_cast_le_one v hna _)
        hSize21 x y hLamBound hΨ A
      rwa [pow_zero, one_mul] at h)
  rw [hProdBound Height.mulHeight₁, hSlotAdd, Height.mulHeight₁_pow, Height.mulHeight₁_pow,
    Height.mulHeight₁_inv] at hMainBound
  have hHeightLe27 : Height.mulHeight₁ (leadingCoeff3 : F) ≤ |(leadingCoeff3 : ℝ)| ^ d := by
    have h := mulHeight_int_cast_le (K := F) leadingCoeff3 hPolyAux10
    rwa [hSlotAdd] at h
  have hpos : ∀ t : F, 0 < Height.mulHeight₁ t := Height.mulHeight₁_pos
  have hlog : logHeight₁ (eval ![x, y] A) ≤ d * Real.log C + (k * logHeight₁ x +
      (k * Real.log (Height.mulHeight₁ (leadingCoeff3 : F)) +
        ∑ m ∈ A.support, logHeight₁ (A.coeff m))) := by
    have hConstPos2 : 0 < C := by positivity
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (hpos _) hMainBound).trans (le_of_eq ?_)
    have hp : 0 < ∏ m ∈ A.support, Height.mulHeight₁ (A.coeff m) :=
      Finset.prod_pos fun m _ ↦ hpos _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_prod (fun m _ ↦ (hpos _).ne'),
      Height.logHeight₁_eq_log_mulHeight₁]
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcard : (A.support.card : ℝ) ≤ ((auxDegreeBound3 n : ℝ) + 1) ^ 2 := by
    exact_mod_cast card_support_le_square_of_degree (auxDegreeBound3 n) A hA.1
  have hFactorD : (k : ℝ) ≤ auxDegreeBound3 n := by exact_mod_cast hA.1
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogN2 : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by linarith)
    linarith
  have hLogTLe : Real.log T ≤ 3 * n := by
    rw [hT, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hLogNe : Real.log C ≤ A.support.card + 3 * n * k := by
    rw [hC, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < A.support.card + 1 by positivity)
    nlinarith
  have hLogL : Real.log (Height.mulHeight₁ (leadingCoeff3 : F)) ≤ d * n := by
    have hLamBound2 : (1 : ℝ) ≤ |(leadingCoeff3 : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hPolyAux10
    have hLogTwo3 : |(leadingCoeff3 : ℝ)| ≤ 2 ^ n := hCoeffBound _
    calc Real.log (Height.mulHeight₁ (leadingCoeff3 : F)) ≤ Real.log (|(leadingCoeff3 : ℝ)| ^ d) :=
          Real.log_le_log (hpos _) hHeightLe27
      _ = d * Real.log |(leadingCoeff3 : ℝ)| := Real.log_pow _ _
      _ ≤ d * Real.log (2 ^ n) := by
          gcongr
      _ = d * (n * Real.log 2) := by rw [Real.log_pow]
      _ ≤ d * n :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have hSum10 : ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ A.support.card * (d * J) := by
    have hq : ∀ m ∈ A.support, logHeight₁ (A.coeff m) ≤ d * J := by
      intro m _
      have h : logHeight₁ (A.coeff m) / d ≤ J := hA.2 m
      rw [div_le_iff₀ hdNonneg] at h
      linarith
    calc ∑ m ∈ A.support, logHeight₁ (A.coeff m) ≤ ∑ _m ∈ A.support, (d : ℝ) * J :=
          Finset.sum_le_sum hq
      _ = A.support.card * (d * J) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hJNonneg : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hX : (A.support.card : ℝ) * (J + 1) + 4 * n * k ≤
      ((auxDegreeBound3 n : ℝ) + 1) ^ 2 * (J + 2 * n + 2) := by
    have hD0 : (0 : ℝ) ≤ auxDegreeBound3 n := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_right hcard (by linarith : (0 : ℝ) ≤ J + 1)
    have e2 := mul_le_mul_of_nonneg_left hFactorD (by linarith : (0 : ℝ) ≤ 4 * n)
    have e3 : 4 * (auxDegreeBound3 n : ℝ) ≤ ((auxDegreeBound3 n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((auxDegreeBound3 n : ℝ) - 1)]
    have hEstimate12 := mul_le_mul_of_nonneg_left e3 hnNonneg
    nlinarith
  have f1 := mul_le_mul_of_nonneg_left hLogNe hdNonneg.le
  have f2 := mul_le_mul_of_nonneg_left hLogL hkReal
  have hCombined3 := mul_le_mul_of_nonneg_left hX hdNonneg.le
  nlinarith

theorem combined_error_le_sixth_power (n J : ℕ) (hn : 1 ≤ n) :
    quadraticDegreeBound n * (400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2) * (J + n) + (auxDegreeBound3 n + 1) ^ 2 * (J + 2 * n + 2) ≤
      (J + auxDegreeBound3 n) ^ 6 := by
  have hN : quadraticDegreeBound n ≤ 252 * n ^ 2 := by
    unfold quadraticDegreeBound
    nlinarith
  have hSumBound7 : 52 * n ≤ auxDegreeBound3 n := by
    unfold auxDegreeBound3
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) n)
  generalize quadraticDegreeBound n = N at *
  generalize auxDegreeBound3 n = D at *
  have hD1 : 1 ≤ D := by omega
  have h1 : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have h3 : 806400 * n ^ 3 + 4 ≤ 6 * D ^ 3 := by
    have hc : (52 * n) ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hSumBound7 3
    have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have h4 : 806400 * n ^ 4 + 8 * n + 8 ≤ D ^ 4 := by
    have hc : (52 * n) ^ 4 ≤ D ^ 4 := Nat.pow_le_pow_left hSumBound7 4
    have hnLarge2 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    rw [mul_pow] at hc
    norm_num at hc
    omega
  have hA : N * (400 * (n + 1) * (D + 1) ^ 2) ≤ 806400 * n ^ 3 * D ^ 2 := by
    calc N * (400 * (n + 1) * (D + 1) ^ 2) ≤ (252 * n ^ 2) * (800 * n * (4 * D ^ 2)) :=
          Nat.mul_le_mul hN (Nat.mul_le_mul (by omega) h1)
      _ = 806400 * n ^ 3 * D ^ 2 := by ring
  have hExp : (J + D) ^ 6 = D ^ 6 + 6 * J * D ^ 5 +
      J ^ 2 * (15 * D ^ 4 + 20 * J * D ^ 3 + 15 * J ^ 2 * D ^ 2 + 6 * J ^ 3 * D + J ^ 4) := by
    ring
  calc N * (400 * (n + 1) * (D + 1) ^ 2) * (J + n) + (D + 1) ^ 2 * (J + 2 * n + 2)
      ≤ 806400 * n ^ 3 * D ^ 2 * (J + n) + 4 * D ^ 2 * (J + 2 * n + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ h1)
    _ = J * D ^ 2 * (806400 * n ^ 3 + 4) + D ^ 2 * (806400 * n ^ 4 + 8 * n + 8) := by ring
    _ ≤ J * D ^ 2 * (6 * D ^ 3) + D ^ 2 * D ^ 4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h4)
    _ = 6 * J * D ^ 5 + D ^ 6 := by ring
    _ ≤ (J + D) ^ 6 := by
        rw [hExp]
        omega

end uniformizer_dvd_of_reduction_zero

theorem frame_bound_of_auxiliary_relations : FrameCountHeightInequality := by
  intro F _ _ n Ψ c s b x y hFApplied J f Φ _hf hΦ hC hfx
  obtain ⟨A, r, S, hAProp2, hADegree, hr, hrBound8, hr0, hCardS, hSProp, hloc⟩ :=
    uniformizer_dvd_of_reduction_zero.exists_auxiliary_with_valuation_bound n Ψ c s b x y hFApplied J f Φ hΦ hC hfx
  by_cases hα : eval ![x, y] A = 0
  · exact Or.inl (uniformizer_dvd_of_reduction_zero.height_monic_root_le_cube n J r x hr hrBound8 (hr0 hα))
  right
  have hn : 1 ≤ n := (uniformizer_dvd_of_reduction_zero.frame_exists_bounded_unit_control n Ψ c s b x y hFApplied).1
  have hU := uniformizer_dvd_of_reduction_zero.count_poles_or_zeros_le_four_parts x (Polynomial.aeval x f) hfx
    (fun v => ∃ q ∈ ({x} : Finset F), 1 < v.valuation F q) (fun v => ∃ q ∈ S, 1 < v.valuation F q)
    (fun v => ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
      v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j))
    (fun v => v.valuation F (eval ![x, y] A) ≤ WithZero.exp (-((quadraticDegreeBound n : ℕ) : ℤ))) (by
      intro v hWitness
      by_cases h1 : 1 < v.valuation F x
      · exact Or.inl ⟨x, Finset.mem_singleton_self x, h1⟩
      by_cases h2 : ∃ q ∈ S, 1 < v.valuation F q
      · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧
          v.valuation F (s i / s j) < 1 ∧ WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
      · exact Or.inr (Or.inr (Or.inl h3))
      refine Or.inr (Or.inr (Or.inr ?_))
      push Not at h2
      exact hloc v h2 (not_lt.mp h1) (hWitness.resolve_left h1) h3)
  have h1 := (uniformizer_dvd_of_reduction_zero.count_poles_and_ratio_gaps_le
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) {x} s).1
  have h2 := (uniformizer_dvd_of_reduction_zero.count_poles_and_ratio_gaps_le
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).1
  have h3 := (uniformizer_dvd_of_reduction_zero.count_poles_and_ratio_gaps_le
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) S s).2 hFApplied.point.1.2.1
  have h4 := uniformizer_dvd_of_reduction_zero.mul_count_small_le_logHeight
    (fun v => 1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) _ hα (quadraticDegreeBound n)
  have h5 := uniformizer_dvd_of_reduction_zero.logHeight_eval_le_of_frame n Ψ c s b x y hFApplied J A hAProp2
  have hL := uniformizer_dvd_of_reduction_zero.combined_error_le_sixth_power n J hn
  rw [Finset.sum_singleton] at h1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h6 : ∑ q ∈ S, logHeight₁ q ≤ S.card * (finrank ℚ F * (J + n)) := by
    have hq : ∀ q ∈ S, logHeight₁ q ≤ finrank ℚ F * (J + n) := by
      intro q hq
      have := hSProp q hq
      unfold ht at this
      rw [div_le_iff₀ hd] at this
      linarith
    calc ∑ q ∈ S, logHeight₁ q ≤ ∑ _q ∈ S, ((finrank ℚ F : ℝ) * (J + n)) := Finset.sum_le_sum hq
      _ = S.card * (finrank ℚ F * (J + n)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hH : 0 ≤ logHeight₁ x := by
    unfold logHeight₁
    exact Real.log_nonneg (one_le_mulHeight₁ x)
  have hN : (0 : ℝ) ≤ quadraticDegreeBound n := Nat.cast_nonneg _
  have hK : (S.card : ℝ) ≤ 400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2 := by exact_mod_cast hCardS
  have hdeg : ((A.totalDegree : ℕ) : ℝ) + 2 * quadraticDegreeBound n + 1 ≤ quadraticDegreeBound n * f.natDegree := by
    exact_mod_cast hADegree
  have hL' : ((quadraticDegreeBound n : ℕ) : ℝ) * (400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2) * (J + n) +
      (auxDegreeBound3 n + 1) ^ 2 * (J + 2 * n + 2) ≤ (J + auxDegreeBound3 n) ^ 6 := by exact_mod_cast hL
  have hNotConstant : (0 : ℝ) ≤ J + n := by positivity
  have m1 := mul_le_mul_of_nonneg_left hU hN
  have rho_inv_mul_rho := mul_le_mul_of_nonneg_left h1 hN
  have hBound2_2 := mul_le_mul_of_nonneg_left (h2.trans h6) hN
  have hMul2 := mul_le_mul_of_nonneg_left h3 hN
  have hStep := mul_le_mul_of_nonneg_right hdeg hH
  have hKeyAux := mul_le_mul_of_nonneg_left hL' hd.le
  have hMemPow : (quadraticDegreeBound n : ℝ) * (S.card * (finrank ℚ F * (J + n))) ≤
      finrank ℚ F * ((quadraticDegreeBound n : ℝ) * (400 * (n + 1) * (auxDegreeBound3 n + 1) ^ 2) * (J + n)) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hN (mul_nonneg hd.le hNotConstant))
    nlinarith
  have key : (quadraticDegreeBound n : ℝ) * primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (quadraticDegreeBound n + 1) * logHeight₁ x ≤
      quadraticDegreeBound n * smallOrderCount s + quadraticDegreeBound n * f.natDegree * logHeight₁ x +
        finrank ℚ F * ((J + auxDegreeBound3 n) ^ 6) := by
    beta_reduce at m1 rho_inv_mul_rho hBound2_2 hMul2 h4 ⊢
    linarith
  unfold ht
  apply le_of_mul_le_mul_right _ hd
  have e1 : ∀ t : ℝ, t / (finrank ℚ F : ℝ) * finrank ℚ F = t := fun t => div_mul_cancel₀ t hd.ne'
  have e2 : ((quadraticDegreeBound n : ℝ) * primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F +
      (quadraticDegreeBound n + 1) * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      quadraticDegreeBound n * primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) =>
      1 < v.valuation F x ∨ v.valuation F (Polynomial.aeval x f) < 1) + (quadraticDegreeBound n + 1) * logHeight₁ x := by
    field_simp
  have e3 : ((quadraticDegreeBound n : ℝ) * smallOrderCount s / finrank ℚ F + (J + auxDegreeBound3 n) ^ 6 +
      quadraticDegreeBound n * f.natDegree * (logHeight₁ x / finrank ℚ F)) * finrank ℚ F =
      quadraticDegreeBound n * smallOrderCount s + quadraticDegreeBound n * f.natDegree * logHeight₁ x + finrank ℚ F * ((J + auxDegreeBound3 n) ^ 6) := by
    field_simp
    ring
  rw [e2, e3]
  exact key

end ArithmeticCore.DiophantineExamples.Field
