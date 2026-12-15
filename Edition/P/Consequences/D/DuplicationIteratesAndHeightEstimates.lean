/- Reading edition
Decomposes the logarithmic norm of iterated duplication coordinates into a gcd term and
naive height, then combines local divisibility and growth estimates to obtain a height
bound.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

public section

namespace ArithmeticResults

open Filter Topology WeierstrassCurve Height

variable {A B : ℤ}

private lemma duplication_cast_rat (A B : ℤ) (w : Fin 2 → ℤ) :
    (fun i ↦ ((duplicationForms A B w i : ℤ) : ℚ)) = duplicationForms A B (fun i ↦ (w i : ℚ)) := by
  ext i; fin_cases i <;> simp [duplicationForms]

private lemma duplication_smul {R : Type} [CommRing R] (A B : ℤ) (c : R) (w : Fin 2 → R) :
    duplicationForms A B (c • w) = c ^ 4 • duplicationForms A B w := by
  ext i; fin_cases i <;> simp [duplicationForms] <;> ring

private lemma duplication_xRep_ne_zero (hF : DuplicationXRepFormula) (hD : shortDiscriminantFactor A B ≠ 0)
    (Q : ShortCurvePoint A B) : duplicationForms A B Q.xRep ≠ 0 := by
  obtain ⟨t, -, ht⟩ := hF A B hD Q
  intro h
  exact (2 • Q).xRep_ne_zero (by rw [ht, h, smul_zero])

private lemma exists_coprime_rep (P : ShortCurvePoint A B) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧
      ∃ s : ℚ, s ≠ 0 ∧ (fun i ↦ (v i : ℚ)) = s • P.xRep := by
  match P with
  | 0 =>
    exact ⟨![1, 0], by simpa using isCoprime_one_left, 1, one_ne_zero,
      by ext i; fin_cases i <;> simp⟩
  | .some x y h =>
    refine ⟨![x.num, x.den], ?_, x.den, by exact_mod_cast x.den_nz, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      exact x.reduced
    · ext i; fin_cases i <;> simp [Rat.den_mul_eq_num]

private lemma xRep_eq_of_point_ne_zero {P : ShortCurvePoint A B} (hP : P ≠ 0) :
    ∃ x : ℚ, P.xRep = ![x, 1] := by
  match P with
  | 0 => exact absurd rfl hP
  | .some x y h => exact ⟨x, rfl⟩

private lemma int_pair_norm_eq_max_abs (w : Fin 2 → ℤ) : ‖w‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
    fin_cases i <;> simp [Int.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 0
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm w 1

private lemma naiveHeight_eq_log_primitive_norm (P : ShortCurvePoint A B) (w : Fin 2 → ℤ)
    (hw : IsCoprime (w 0) (w 1)) (s : ℚ) (hs : s ≠ 0)
    (hws : (fun i ↦ (w i : ℚ)) = s • P.xRep) : P.naiveHeight = Real.log ‖w‖ := by
  have hg : Finset.univ.gcd w = 1 := by
    have hu : IsUnit (Finset.univ.gcd w) :=
      hw.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd, normalize_eq_one.mpr hu]
  have hsup : (⨆ i, |w i|) = max |w 0| |w 1| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
  rw [P.naiveHeight_eq_logHeight, ← logHeight_smul_eq_logHeight P.xRep hs, ← hws]
  have := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  rw [show ((↑) : ℤ → ℚ) ∘ w = fun i ↦ (w i : ℚ) from rfl] at this
  rw [this, hsup, int_pair_norm_eq_max_abs]
  push_cast
  rfl

private lemma duplication_iterate_primitive_factor (hD : shortDiscriminantFactor A B ≠ 0) (hF : DuplicationXRepFormula)
    (hN : NonsingularDuplicationGcdUnit) (P : ShortCurvePoint A B) (v : Fin 2 → ℤ) (hWitness : IsCoprime (v 0) (v 1))
    (s : ℚ) (hs : s ≠ 0) (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    ∃ g : ℤ, ∃ w : Fin 2 → ℤ, (duplicationForms A B)^[m] v = g • w ∧ g ≠ 0 ∧ IsCoprime (w 0) (w 1) ∧
      (∃ r : ℚ, r ≠ 0 ∧ (fun i ↦ (w i : ℚ)) = r • ((2 ^ m) • P).xRep) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ hasSingularReduction p ((2 ^ i) • P)) → ¬ (p : ℤ) ∣ g := by
  induction m with
  | zero =>
    refine ⟨1, v, by simp, one_ne_zero, hWitness, ⟨s, hs, by simpa using hvs⟩, fun p hp _ _ h ↦ ?_⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    obtain ⟨g, w, hMain, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := ih
    obtain ⟨t, ht, hQLe2⟩ := hF A B hD ((2 ^ m) • P)
    have hcast : ∀ i, ((duplicationForms A B w i : ℤ) : ℚ) = r ^ 4 * duplicationForms A B ((2 ^ m) • P).xRep i := by
      intro i
      have := congrFun (duplication_cast_rat A B w) i
      rw [this, hwr, duplication_smul, Pi.smul_apply, smul_eq_mul]
    have hu : duplicationForms A B w ≠ 0 := by
      intro h0
      apply duplication_xRep_ne_zero hF hD ((2 ^ m) • P)
      ext i
      have := hcast i
      rw [h0] at this
      simpa [pow_ne_zero 4 hr] using this.symm
    set u := duplicationForms A B w with huDef
    have hpos : 0 < Int.gcd (u 0) (u 1) := by
      rw [Int.gcd_pos_iff]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hu
      ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    set h := Int.gcd (u 0) (u 1) with hh
    have hdvd : ∀ i, (h : ℤ) ∣ u i := by
      intro i; fin_cases i
      · exact Int.gcd_dvd_left ..
      · exact Int.gcd_dvd_right ..
    have hhNonneg2 : (h : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine ⟨g ^ 4 * h, fun i ↦ u i / h, ?_,
      mul_ne_zero (pow_ne_zero _ hg0) (by exact_mod_cast hpos.ne'), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hMain, duplication_smul]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, Int.mul_ediv_cancel' (hdvd i)]
    · exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hpos)
    · refine ⟨(h : ℚ)⁻¹ * r ^ 4 * t⁻¹, by simp [hhNonneg2, hr, ht], ?_⟩
      have h2 : (2 ^ (m + 1)) • P = 2 • (2 ^ m) • P := by rw [pow_succ', mul_smul]
      rw [h2, hQLe2]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.cast_div (hdvd i) hhNonneg2, hcast i, Int.cast_natCast]
      field_simp
    · intro p hp hFifth hSingle4 hpg
      have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpPrimeInt.dvd_or_dvd hpg with h1 | h1
      · exact hgp p hp hFifth hSingle4 (hpPrimeInt.dvd_of_dvd_pow h1)
      · refine hN A B hD p hp hFifth ((2 ^ m) • P) (hSingle4 m) (w 0) (w 1) hw ⟨r, ?_⟩ ?_
        · rw [← hwr]; ext i; fin_cases i <;> rfl
        · rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
          exact h1

private lemma duplication_iterate_gcd_height (hD : shortDiscriminantFactor A B ≠ 0) (hF : DuplicationXRepFormula)
    (hN : NonsingularDuplicationGcdUnit)
    (P : ShortCurvePoint A B) (v : Fin 2 → ℤ) (hWitness : IsCoprime (v 0) (v 1)) (s : ℚ) (hs : s ≠ 0)
    (hvs : (fun i ↦ (v i : ℚ)) = s • P.xRep) (m : ℕ) :
    Int.gcd ((duplicationForms A B)^[m] v 0) ((duplicationForms A B)^[m] v 1) ≠ 0 ∧
    Real.log ‖(duplicationForms A B)^[m] v‖ =
      Real.log (Int.gcd ((duplicationForms A B)^[m] v 0) ((duplicationForms A B)^[m] v 1) : ℝ) +
        ((2 ^ m) • P).naiveHeight ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → (∀ i : ℕ, ¬ hasSingularReduction p ((2 ^ i) • P)) →
      padicValNat p (Int.gcd ((duplicationForms A B)^[m] v 0) ((duplicationForms A B)^[m] v 1)) = 0 := by
  obtain ⟨g, w, hMain, hg0, hw, ⟨r, hr, hwr⟩, hgp⟩ := duplication_iterate_primitive_factor hD hF hN P v hWitness s hs hvs m
  have hc : Int.gcd ((duplicationForms A B)^[m] v 0) ((duplicationForms A B)^[m] v 1) = g.natAbs := by
    rw [hMain, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hw, mul_one]
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero hw
  rw [hc]
  refine ⟨Int.natAbs_ne_zero.mpr hg0, ?_, fun p hp hFifth hSingle4 ↦ padicValNat.eq_zero_of_not_dvd ?_⟩
  · rw [hMain, norm_smul, Real.log_mul (norm_ne_zero_iff.mpr hg0) (norm_ne_zero_iff.mpr hw0),
      naiveHeight_eq_log_primitive_norm _ w hw r hr hwr, Int.norm_eq_abs]
    simp
  · intro hdvd
    exact hgp p hp hFifth hSingle4 (Int.natCast_dvd.mpr hdvd)

private lemma log_eq_sum_padicVal_mul_log {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, p.Prime) :
    Real.log n = ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun p hpS ↦ by rw [Nat.factorization_def n (hp p hpS)]
  · intro p hpS hpn
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
      ⟨hp p hpS, hd, hn⟩)]
    simp

private lemma cast_four_pow_choose_two (j : ℕ) :
    ((4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 : ℕ) : ℝ) =
      (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 := by
  have hq : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
    Nat.cast_sub hq]
  push_cast
  ring

private lemma log_two_le_coeff_height (A B : ℤ) : Real.log 2 ≤ shortCurveHeight A B :=
  Real.log_le_log two_pos (le_max_right _ _)

private lemma log_four_disc_le_eight_coeff_height (A B : ℤ) :
    Real.log ((4 * shortDiscriminantFactor A B).natAbs : ℝ) ≤ 8 * shortCurveHeight A B := by
  set X : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 with hX
  have hIndexJ : shortCurveHeight A B = Real.log X := rfl
  have h1 : |(A : ℝ) ^ 3| ≤ X := by
    rw [abs_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_max_right _ _
  have hM : ((4 * shortDiscriminantFactor A B).natAbs : ℝ) ≤ 2 ^ 7 * X := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [shortDiscriminantFactor]
    obtain ⟨hLeAux2, h1b⟩ := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B : ℝ)]
  rcases eq_or_ne (4 * shortDiscriminantFactor A B).natAbs 0 with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    have := log_two_le_coeff_height A B
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hpos : (0 : ℝ) < (4 * shortDiscriminantFactor A B).natAbs := by exact_mod_cast Nat.pos_of_ne_zero h0
  calc Real.log ((4 * shortDiscriminantFactor A B).natAbs : ℝ) ≤ Real.log (2 ^ 7 * X) := Real.log_le_log hpos hM
    _ = 7 * Real.log 2 + shortCurveHeight A B := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hIndexJ]; push_cast; ring
    _ ≤ 8 * shortCurveHeight A B := by linarith [log_two_le_coeff_height A B]

private lemma log_factorial_four_pow_le (A B : ℤ) (j : ℕ) :
    Real.log ((4 ^ j).factorial : ℝ) ≤ 2 * 4 ^ j * j * shortCurveHeight A B := by
  have hf : ((4 ^ j).factorial : ℝ) ≤ ((4 : ℝ) ^ j) ^ (4 ^ j) := by
    exact_mod_cast Nat.factorial_le_pow (4 ^ j)
  have hpos : (0 : ℝ) < (4 ^ j).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hIndexJ := log_two_le_coeff_height A B
  calc Real.log ((4 ^ j).factorial : ℝ) ≤ Real.log (((4 : ℝ) ^ j) ^ (4 ^ j)) :=
        Real.log_le_log hpos hf
    _ = 4 ^ j * j * (2 * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow, h4]; push_cast; ring
    _ ≤ 4 ^ j * j * (2 * shortCurveHeight A B) := by gcongr
    _ = 2 * 4 ^ j * j * shortCurveHeight A B := by ring

private lemma height_bound_with_constant_26_add (C : ℝ) (hC : CanonicalHeightConvergence) (hF : DuplicationXRepFormula)
    (hN : NonsingularDuplicationGcdUnit) (hFamilyAux4 : IteratedDeterminantBound C) (hL : DuplicationDetValuationLowerBound)
    (hNAux2 : DuplicationDeterminantNonzero) (hDiv : BadPrimeDeterminantDivisibility) :
    BadPrimeSumBound (26 + 3 * C) := by
  intro A B hD j hj P hP hinj T hT
  choose v hJmBound s hs hvs using fun b ↦ exists_coprime_rep (P b)
  have hNz2 : ∀ b, v b ≠ 0 := fun b h0 ↦ not_isCoprime_zero_zero (by simpa [h0] using hJmBound b)
  have hnp : ∀ b b', b ≠ b' → v b 0 * v b' 1 ≠ v b' 0 * v b 1 := by
    intro b b' hbb' heq
    apply hbb'
    apply hinj
    obtain ⟨x, hx⟩ := xRep_eq_of_point_ne_zero (hP b)
    obtain ⟨x', hx'⟩ := xRep_eq_of_point_ne_zero (hP b')
    have e0 := congrFun (hvs b) 0
    have e1 := congrFun (hvs b) 1
    have hNormEq17 := congrFun (hvs b') 0
    have e1_2 := congrFun (hvs b') 1
    simp only [hx, hx', Pi.smul_apply, smul_eq_mul] at e0 e1 hNormEq17 e1_2
    simp at e0 e1 hNormEq17 e1_2
    have hq : ((v b 0 * v b' 1 : ℤ) : ℚ) = ((v b' 0 * v b 1 : ℤ) : ℚ) := by rw [heq]
    push_cast at hq
    rw [e0, e1, hNormEq17, e1_2] at hq
    have hxx : x = x' :=
      mul_left_cancel₀ (mul_ne_zero (hs b) (hs b')) (by linear_combination hq)
    show (P b).xRep = (P b').xRep
    rw [hx, hx', hxx]
  have key : ∀ m, j ≤ m →
      ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
        Real.log ((4 ^ j).factorial : ℝ) +
          3 * j * 4 ^ j * Real.log ((4 * shortDiscriminantFactor A B).natAbs : ℝ) +
          3 * j * 4 ^ j * C * shortCurveHeight A B +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) := by
    intro m hjm
    have hcf := fun b ↦ duplication_iterate_gcd_height hD hF hN (P b) (v b) (hJmBound b) (s b) (hs b) (hvs b) m
    set c : (Fin j → Fin 4) → ℕ :=
      fun b ↦ Int.gcd ((duplicationForms A B)^[m] (v b) 0) ((duplicationForms A B)^[m] (v b) 1) with hc
    have hDetAux4 := hNAux2 A B hD j v hNz2 hnp
    have hInd2 := hFamilyAux4 A B hD j m v hjm hNz2
    have hLow4 := fun p hp ↦ hL A B hD p hp j m v hjm hJmBound hDetAux4
    set IsDeterministic := (duplicationEvaluationMatrix A B j v).det with hDet6
    set α : ℝ := ((4 : ℝ) ^ j - 1) / 4 ^ m with hα
    set nn : ℝ := (4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2 with hnn
    set N := IsDeterministic.natAbs with hNSpec
    set M := (4 * shortDiscriminantFactor A B).natAbs with hMDef
    have hMBound : M ≠ 0 := by simp [M, hD]
    have hNBound : N ≠ 0 := Int.natAbs_ne_zero.mpr hDetAux4
    set S : Finset ℕ := N.primeFactors ∪ M.primeFactors ∪ T ∪
      Finset.univ.biUnion (fun b ↦ (c b).primeFactors) with hS
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ((h | h) | h) | ⟨b, h⟩
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
      · exact (hT p h).1
      · exact Nat.prime_of_mem_primeFactors h
    have hTS : T ⊆ S := fun p hp ↦ by simp [S, hp]
    have hLevelParam := log_eq_sum_padicVal_mul_log hNBound (fun p hp ↦ by simp [S, hp]) hSp
    have hLogMax := log_eq_sum_padicVal_mul_log hMBound (fun p hp ↦ by simp [S, hp]) hSp
    have hlc : ∀ b, Real.log (c b) = ∑ p ∈ S, (padicValNat p (c b) : ℝ) * Real.log p :=
      fun b ↦ log_eq_sum_padicVal_mul_log (hcf b).1 (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hp⟩)) hSp
    have hcard : (Finset.univ : Finset (Fin j → Fin 4)).card = 4 ^ j := by simp
    have hValEq : ∀ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) ≤ (padicValNat p N : ℝ) := by
      intro p hpS
      have hp := hSp p hpS
      have hM' : (0 : ℝ) ≤ 3 * j * 4 ^ j * (padicValNat p M : ℝ) := by positivity
      by_cases hpT : p ∈ T
      · obtain ⟨-, hFifth, hpAux, hSingle4⟩ := hT p hpT
        have hz : ∀ b, padicValNat p (c b) = 0 := fun b ↦ (hcf b).2.2 p hp hFifth (hSingle4 b)
        have hDivEq2 := hDiv A B hD p hp hFifth hpAux j hj v
        have := Fact.mk hp
        have he : 4 ^ (j - 1) * (4 ^ (j - 1) - 1) / 2 ≤ padicValNat p N := by
          rw [← padicValNat_dvd_iff_le hNBound]
          have := Int.natAbs_dvd_natAbs.mpr hDivEq2
          simpa [Int.natAbs_pow] using this
        have heBound2 : nn ≤ (padicValNat p N : ℝ) := by
          rw [hnn, ← cast_four_pow_choose_two]; exact_mod_cast he
        simp only [hpT, ↓reduceIte, hz, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
        linarith
      · have h1 := hLow4 p hp
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h1
        simp only [hpT, ↓reduceIte, zero_add]
        have e1 : (padicValInt p IsDeterministic : ℝ) = padicValNat p N := rfl
        have e2 : (padicValInt p (4 * shortDiscriminantFactor A B) : ℝ) = padicValNat p M := rfl
        rw [e1, e2] at h1
        push_cast at h1
        linarith
    have hLogP3 : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ ↦ Real.log_natCast_nonneg p
    have hsum := Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hValEq p hp) (hLogP3 p hp)
    have hKPow : ∑ p ∈ S, (if p ∈ T then nn else 0) * Real.log p = nn * ∑ p ∈ T, Real.log p := by
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, Finset.mul_sum]
    have E2 : ∑ p ∈ S, (∑ b, α * (padicValNat p (c b) : ℝ)) * Real.log p =
        ∑ b, α * Real.log (c b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hlc b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have GeometricPointStabilizers : ∑ p ∈ S, (3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        3 * j * 4 ^ j * Real.log M := by
      rw [hLogMax, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hsplit : ∑ p ∈ S, ((if p ∈ T then nn else 0) + ∑ b, α * (padicValNat p (c b) : ℝ) -
        3 * j * 4 ^ j * (padicValNat p M : ℝ)) * Real.log p =
        nn * ∑ p ∈ T, Real.log p + ∑ b, α * Real.log (c b) - 3 * j * 4 ^ j * Real.log M := by
      rw [← hKPow, ← E2, ← GeometricPointStabilizers, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsplit, ← hLevelParam] at hsum
    have hLogAbsEq2 : Real.log |(IsDeterministic : ℝ)| = Real.log N := by
      rw [hNSpec, Nat.cast_natAbs, Int.cast_abs]
    have hEAux7 : ∑ b, (α * Real.log ‖(duplicationForms A B)^[m] (v b)‖ + 3 * j * C * shortCurveHeight A B) =
        ∑ b, α * Real.log (c b) +
          ∑ b, ((4 : ℝ) ^ j - 1) * (((2 ^ m) • P b).naiveHeight / 4 ^ m) +
          3 * j * 4 ^ j * C * shortCurveHeight A B := by
      have hk : ∑ _b : Fin j → Fin 4, 3 * (j : ℝ) * C * shortCurveHeight A B =
          3 * j * 4 ^ j * C * shortCurveHeight A B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      rw [← hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hcf b).2.1, hα]
      ring
    rw [hLogAbsEq2, hEAux7] at hInd2
    linarith
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin j → Fin 4))
    fun b _ ↦ (hC A B hD (P b)).const_mul ((4 : ℝ) ^ j - 1)
  have hfin := ge_of_tendsto (hlim.const_add (Real.log ((4 ^ j).factorial : ℝ) +
      3 * j * 4 ^ j * Real.log ((4 * shortDiscriminantFactor A B).natAbs : ℝ) +
      3 * j * 4 ^ j * C * shortCurveHeight A B)) (eventually_atTop.2 ⟨j, key⟩)
  rw [← Finset.mul_sum] at hfin
  have hM := log_four_disc_le_eight_coeff_height A B
  have hM' : 3 * (j : ℝ) * 4 ^ j * Real.log ((4 * shortDiscriminantFactor A B).natAbs : ℝ) ≤
      3 * j * 4 ^ j * (8 * shortCurveHeight A B) :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have hFactor2 := log_factorial_four_pow_le A B j
  linarith

theorem height_bound_of_duplication_estimates : BadPrimeSumStep := by
  intro hC hF _ hU hL hNAux2 hDiv hN
  have h := height_bound_with_constant_26_add _ hC hF hN hU hL hNAux2 hDiv
  have e : ((baseExponent2 : ℕ) : ℝ) = 26 + 3 * (duplicationConstant : ℝ) := by
    norm_num [baseExponent2, duplicationConstant]
  rw [e]
  exact h

end ArithmeticResults
