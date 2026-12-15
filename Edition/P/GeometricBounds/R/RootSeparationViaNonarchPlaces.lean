/- Reading edition
Uses nonarchimedean bounds on discriminants and prime parts of integers to prove an upper
bound on root separation in terms of radicals of leading coefficient and discriminant.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace root_separation_upper_bound

lemma nonarch_abs_int_cast_le_one2 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma nonarchimedean_nat_cast_le_one3 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using nonarch_abs_int_cast_le_one2 w hw (n : ℤ)

lemma nonarch_abs_le_of_dvd {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (nonarch_abs_int_cast_le_one2 w hw k)

lemma nonarch_abs_coprime_eq_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := nonarch_abs_int_cast_le_one2 w hw a
  have hb := nonarch_abs_int_cast_le_one2 w hw b
  have hm1 := nonarch_abs_int_cast_le_one2 w hw m
  have hn1 := nonarch_abs_int_cast_le_one2 w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma exists_prime_dvd_of_abs_lt_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have hProdBound : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have hBase4 : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [hProdBound, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (nonarchimedean_nat_cast_le_one3 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end root_separation_upper_bound

namespace root_separation_upper_bound

def primeFactorComplement (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma prime_factor_complement_pos (a b : ℤ) : 0 < primeFactorComplement a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma prime_factor_complement_dvd (a b : ℤ) : (primeFactorComplement a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma is_coprime_prime_factor_complement {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (primeFactorComplement a b : ℤ) a := by
  have hcop : Nat.Coprime (primeFactorComplement a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma radius_mul_eq_mul_prime_factor_complement {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : radical3 (a * b) =
    radical3 a * primeFactorComplement a b := by
  unfold radical3 primeFactorComplement
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma abs_prime_factor_complement_eq {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (primeFactorComplement a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold primeFactorComplement
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases nonarch_abs_coprime_eq_one w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end root_separation_upper_bound

namespace root_separation_upper_bound

lemma le_of_le_one_of_le_sq {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma le_mul_of_le_sq_both {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma nonarch_discr_prime_part_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : NonarchDiscrBounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : IsRootFactorization f α) :
    w ((((f.discr : ℚ) / (primeFactorComplement f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      absoluteDiameter w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ absoluteDiameter w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (primeFactorComplement f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (prime_factor_complement_pos _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (primeFactorComplement f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases nonarch_abs_coprime_eq_one w hw (is_coprime_prime_factor_complement hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (primeFactorComplement f.discr f.leadingCoeff : K) := by
      have := nonarch_abs_le_of_dvd w hw (prime_factor_complement_dvd f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have hAAux4 : 1 ≤ w (f.leadingCoeff : K) * absoluteDiameter w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have hPBound2 : 1 ≤ absoluteDiameter w α * w (primeFactorComplement f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ hPBound2

lemma nonarch_discr_div_lead_sq_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : NonarchDiscrBounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : IsRootFactorization f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ absoluteDiameter w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hNonneg : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hNonneg _)]
  nlinarith

end root_separation_upper_bound

namespace root_separation_upper_bound

lemma nonarch_scaled_discr_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : NonarchDiscrBounds) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : IsRootFactorization f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (primeFactorComplement f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ absoluteDiameter w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ absoluteDiameter w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hNonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hwAux5 : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast hNonneg)
  have hwMem : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (primeFactorComplement f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (prime_factor_complement_pos _ _).ne')
  have hBasicBound := nonarchimedean_nat_cast_le_one3 w hw d
  have hD1 := nonarch_abs_int_cast_le_one2 w hw f.discr
  have hA1 := nonarch_abs_int_cast_le_one2 w hw f.leadingCoeff
  have hWidthPos := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos hwAux5 hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (primeFactorComplement f.leadingCoeff f.discr : K) = 1 := by
      rcases nonarch_abs_coprime_eq_one w hw (is_coprime_prime_factor_complement hNonneg f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := le_of_le_one_of_le_sq hD1 (mul_nonneg hwAux5.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have hPBound3 : w (f.discr : K) ≤ w (primeFactorComplement f.leadingCoeff f.discr : K) := by
      have := nonarch_abs_le_of_dvd w hw (prime_factor_complement_dvd f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases hAux6 : 1 ≤ absoluteDiameter w α
    · nlinarith
    · push Not at hAux6
      have hEstimate36 : absoluteDiameter w α ^ 2 ≤ absoluteDiameter w α := by nlinarith
      have hDLt : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, hLD, hwl⟩ := exists_prime_dvd_of_abs_lt_one w hw hD hDLt
      have hlAux : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := nonarch_abs_le_of_dvd w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [abs_prime_factor_complement_eq w hw hD hl hLD hlAux hwl]
      have hWlPos : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have hLogD : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases nonarch_abs_coprime_eq_one w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have hdBound2 : w (d : K) ≤ w (l : K) := by
          have := nonarch_abs_le_of_dvd w hw hLogD
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm hBasicBound (not_lt.mp hdl)
        have hTLe := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) hAux6
        have hPowBound8 : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one hWlPos.le hwl.le (by omega)
        have := le_mul_of_le_sq_both hwMem.le hWlPos.le hW (by linarith) h2
        rw [hd']
        nlinarith

end root_separation_upper_bound

namespace root_separation_upper_bound

lemma mem_roots_map_of_mem_root_set {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma pair_le_of_mem_of_ne {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (hNonzero : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [hNonzero])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma roots_eq_of_nat_degree_le_one {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra hNonzero
  have h := Multiset.card_le_card (pair_le_of_mem_of_ne (mem_roots_map_of_mem_root_set ha) (mem_roots_map_of_mem_root_set hb) hNonzero)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma discr_quadratic_eq_roots (hDBound3 : DiscrRootFormula) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (hNonzero : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (pair_le_of_mem_of_ne (mem_roots_map_of_mem_root_set ha) (mem_roots_map_of_mem_root_set hb) hNonzero)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : IsRootFactorization f ![α, β] := by
    unfold IsRootFactorization
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := hDBound3 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end root_separation_upper_bound

namespace root_separation_upper_bound

lemma le_mul_min_mul {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma le_mul_of_cancel_positive_factor {x Reduction4 R scaleFactor8 substitutionPower P Y hInvol : ℝ} (hBc :
    0 ≤ Reduction4) (hRpowBound : 0 ≤ scaleFactor8) (hrSpec : 0 ≤ substitutionPower)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ hInvol) (hR : R = substitutionPower * P)
    (h : x ≤ Reduction4 * (R * scaleFactor8) * (Y / P)) : x ≤ Reduction4 * hInvol * (substitutionPower * Y) * scaleFactor8 := by
  have e : Reduction4 * (substitutionPower * P * scaleFactor8) * (Y / P) = Reduction4 * (substitutionPower * Y) * scaleFactor8 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ Reduction4 * (substitutionPower * Y) * scaleFactor8 := by positivity
  nlinarith

lemma scaled_bound_of_product {x Reduction4 R scaleFactor8 levelA substitutionPower Y a hInvol : ℝ} (hBc :
    0 ≤ Reduction4) (hRpowBound : 0 ≤ scaleFactor8) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ hInvol) (hR : R ≤ levelA * substitutionPower) (hRBound : 0 ≤ R)
    (h : x ≤ Reduction4 * (R * scaleFactor8) * (Y / a)) : a * x ≤ Reduction4 * hInvol * levelA * (substitutionPower *
        Y) * scaleFactor8 := by
  have e : a * (Reduction4 * (R * scaleFactor8) * (Y / a)) = Reduction4 * R * Y * scaleFactor8 := by
    field_simp
  have h1 : a * x ≤ Reduction4 * R * Y * scaleFactor8 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : Reduction4 * R * Y * scaleFactor8 ≤ Reduction4 * (levelA * substitutionPower) * Y * scaleFactor8 := by
    gcongr
  have : 0 ≤ Reduction4 * (levelA * substitutionPower) * Y * scaleFactor8 := by
    have : 0 ≤ levelA * substitutionPower := le_trans hRBound hR
    positivity
  nlinarith

lemma scaled_bound_pair {x Reduction4 R scaleFactor8 levelA P Y a hInvol : ℝ} (hBc : 0 ≤ Reduction4) (hRpowBound :
    0 ≤ scaleFactor8) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ hInvol) (hrAux3 : levelA ≤ a) (hR : R = levelA * P)
    (h : x ≤ Reduction4 * (R * scaleFactor8) * (hInvol * Y / (a * P))) :
    a * x ≤ Reduction4 * hInvol * levelA * Y * scaleFactor8 ∧ x ≤ Reduction4 * hInvol * Y * scaleFactor8 := by
  have e : a * (Reduction4 * (levelA * P * scaleFactor8) * (hInvol * Y / (a * P))) = Reduction4 * hInvol * levelA * Y * scaleFactor8 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ Reduction4 * hInvol * levelA * Y * scaleFactor8 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : Reduction4 * hInvol * levelA * Y * scaleFactor8 ≤ a * (Reduction4 * hInvol * Y * scaleFactor8) := by
    have : 0 ≤ Reduction4 * hInvol * Y * scaleFactor8 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (Reduction4 * hInvol * Y * scaleFactor8) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end root_separation_upper_bound

namespace root_separation_upper_bound

lemma quadratic_root_separation_bounds (hDBound3 : DiscrRootFormula) (hS : IntegerPolynomialSizeBounds) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * reducedDiscriminantSize f * radical3 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * radical3 f.leadingCoeff *
        min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) *
          radical3 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hNonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs hNonneg
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have hSqrtLe4 : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have hD3 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases hNonzero : α = β
    · rw [hNonzero, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (discr_quadratic_eq_roots hDBound3 hfd ha hb hNonzero)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, hSqrtLe4]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ radical3 (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have hrAux3 : 1 ≤ radical3 f.leadingCoeff := (hS.1 _).1
  have hrSpec : 1 ≤ radical3 f.discr := (hS.1 _).1
  have hdb : reducedDiscriminantSize f = min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) := by
    unfold reducedDiscriminantSize
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (radical3 f.discr * √|(f.discr : ℝ)|) :=
    le_min hD3 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have hRStep : 1 ≤ radical3 f.leadingCoeff * radical3 (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end root_separation_upper_bound

theorem root_separation_upper_bound : RootSeparationReduction := by
  intro hDBound3 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases hDistLe5 : d = 2
    · subst hDistLe5
      exact ⟨1, fun f hfd hD α hα β hβ => root_separation_upper_bound.quadratic_root_separation_bounds hDBound3 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [root_separation_upper_bound.roots_eq_of_nat_degree_le_one (by omega) hα hβ]
      simp
  · obtain ⟨Reduction4, hReductionPos2, hBc⟩ := hC d ε hε
    refine ⟨Reduction4 * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have hNonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast root_separation_upper_bound.prime_factor_complement_pos _ _
    have hPowLe3 : (0 : ℝ) < (root_separation_upper_bound.primeFactorComplement f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast root_separation_upper_bound.prime_factor_complement_pos _ _
    have hAbsA : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast hNonneg)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (root_separation_upper_bound.prime_factor_complement_pos _ _).ne')))
      (fun K _ _ γ w hγ =>
        root_separation_upper_bound.nonarch_discr_prime_part_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast hNonneg)))
      (fun K _ _ γ w hγ =>
        root_separation_upper_bound.nonarch_discr_div_lead_sq_bound w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have hImageEq2 := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (root_separation_upper_bound.primeFactorComplement f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast hNonneg)
          (by exact_mod_cast (root_separation_upper_bound.prime_factor_complement_pos _ _).ne')))
      (fun K _ _ γ w hγ =>
        root_separation_upper_bound.nonarch_scaled_discr_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ radical3 (f.leadingCoeff * f.discr) := (hS1 _).1
    have hBezout2 : radical3 (f.leadingCoeff * f.discr) ^ (1 + ε) =
        radical3 (f.leadingCoeff * f.discr) * radical3 (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have hRpowBound : 0 ≤ radical3 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := root_separation_upper_bound.radius_mul_eq_mul_prime_factor_complement hNonneg hD
    have hConstBound3 : radical3 (f.leadingCoeff * f.discr) =
        radical3 f.discr * root_separation_upper_bound.primeFactorComplement f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact root_separation_upper_bound.radius_mul_eq_mul_prime_factor_complement hD hNonneg
    have hRBound3 : radical3 (f.leadingCoeff * f.discr) ≤ radical3 f.leadingCoeff * radical3 f.discr :=
      (hS1 _).2.2 _
    have hDiscrRadiusLower : 1 ≤ radical3 f.discr := (hS1 _).1
    have hLeadingCoeffRadiusLe : radical3 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 hNonneg
    have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [hBezout2] at r1 r2 hImageEq2
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 hImageEq2
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at hImageEq2
    have hExp : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [hExp] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have b1 := root_separation_upper_bound.le_mul_of_cancel_positive_factor hReductionPos2 hRpowBound (by linarith)
        (by positivity) hP1 hBasicBound hConstBound3 r1
    have b2 := root_separation_upper_bound.scaled_bound_of_product hReductionPos2 hRpowBound
        (Real.sqrt_nonneg _) hAbsA hBasicBound hRBound3
      (by linarith) r2
    obtain ⟨first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ :=
        root_separation_upper_bound.scaled_bound_pair hReductionPos2 hRpowBound (abs_nonneg _) hAbsA hPowLe3
      (by linarith) hLeadingCoeffRadiusLe hRA hImageEq2
    unfold reducedDiscriminantSize
    rw [hfd]
    exact ⟨root_separation_upper_bound.le_mul_min_mul first_construction_cost_le_size b1,
        root_separation_upper_bound.le_mul_min_mul first_index_card_le_two_pow_T b2⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
