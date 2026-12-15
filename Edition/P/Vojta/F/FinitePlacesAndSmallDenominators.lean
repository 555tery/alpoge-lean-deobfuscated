/- Reading edition
Uses principal powers of two-generator ideals to express the finite height contribution
and bound a common denominator and each infinite place by the normalized height.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open NumberField Module

variable {K : Type} [Field K] [NumberField K]

private lemma finite_place_nonneg (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _

private lemma finite_place_integer_le_one5 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r

private lemma valuation_le_of_mem_pow (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using finite_place_integer_le_one5 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1)) hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (finite_place_nonneg w _) (finite_place_integer_le_one5 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (finite_place_nonneg w _) (finite_place_integer_le_one5 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (finite_place_nonneg w _) (pow_nonneg (le_max_of_le_left (finite_place_nonneg w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)

private lemma exists_pos_pow_eq_span_singleton (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩

private lemma max_place_pow_eq_generator_place (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (finite_place_nonneg w _) (finite_place_integer_le_one5 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact valuation_le_of_mem_pow w a c n g (hg ▸ Ideal.mem_span_singleton_self g)

private lemma finite_prod_mul_ideal_norm_eq_norm (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hI3
  have hIAux : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hIAux; exact hc hIAux
  obtain ⟨n, hn, g, hg⟩ := exists_pos_pow_eq_span_singleton I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hIAux n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcNe : (c : K) ≠ 0 := by exact_mod_cast hc
  have hgNe : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hgNe (pow_ne_zero _ hcNe)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (finite_place_nonneg w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcNe, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, max_place_pow_eq_generator_place w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.mulSupport_finite hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hContN : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hNormGNe : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hNormCNe : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hNormC : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormCNe), ← hgq, ← hNormC, ← map_pow (Algebra.norm ℚ) (c : K) n, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcNe)]
  rw [hq] at hP
  push_cast at hP
  have hFinProdNonneg : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hFinProdNonneg (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp

theorem exists_bounded_denominator (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * StatementData.ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * StatementData.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hxe : algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b = (a : K) / (b : K) := rfl
  rw [hxe]
  set I : Ideal (𝓞 K) := Ideal.span {a, b} with hI3
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbI)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hNonneg6 hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at hbI
    exact hNonneg6 hbI
  have hfin : (∏ᶠ w : FinitePlace K, max (w ((a : K) / b)) 1) = (Ideal.absNorm B : ℝ) := by
    have h1 := finite_prod_mul_ideal_norm_eq_norm a b hNonneg6
    have h2 : |((Algebra.norm ℤ b : ℤ) : ℝ)| = (Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) := by
      rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [h2, mul_comm (Ideal.absNorm I : ℝ)] at h1
    exact mul_right_cancel₀ (by exact_mod_cast hI0) h1
  have hpos : ∀ v : InfinitePlace K, 0 < max (v ((a : K) / b)) 1 ^ v.mult :=
    fun v => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  have hinf : 0 < ∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult :=
    Finset.prod_pos fun v _ => hpos v
  have hExpansion26 : Real.log (∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) := by
    rw [Real.log_prod (fun v _ => (hpos v).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hB' : (0 : ℝ) < Ideal.absNorm B := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hHeight : (finrank ℚ K : ℝ) * StatementData.ht ((a : K) / b) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) +
        Real.log (Ideal.absNorm B : ℝ) := by
    have e1 : (finrank ℚ K : ℝ) * StatementData.ht ((a : K) / b) = Height.logHeight₁ ((a : K) / b) := by
      unfold StatementData.ht; field_simp
    rw [e1, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq, hfin, Real.log_mul hinf.ne' hB'.ne',
      hExpansion26]
  have hS0 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hLogNonneg : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, fun w => ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 K) K) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : K) * (b : K) = (Ideal.absNorm B : K) * (a : K) at e
    have hKAux : (b : K) ≠ 0 := by exact_mod_cast hNonneg6
    field_simp
    linear_combination e
  · have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) ≤
        ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : K) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
    linarith

end ArithmeticCore.V.QuotientClosure
