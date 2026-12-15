/- Reading edition
Uses denominator clearing and eventual sign stability to prove eventual periodicity of
representation by finitely many polynomial sections on the whole plane or nonnegative
quadrant.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial Filter Topology
open scoped Polynomial

namespace SectionPeriodicity

abbrev integerSubring : Subring ℚ := (Int.castRingHom ℚ).range

theorem ev_section_eq_self2 {f : BinaryPolynomial2} {p q : ℚ[X]} (h : aeval ![p, q] f = Polynomial.X) (r : ℚ) :
    ev f (p.eval r, q.eval r) = r := by
  have h2 := congrArg (Polynomial.eval r) h
  rw [aeval_def, polynomial_eval_eval₂, Polynomial.eval_X] at h2
  have e1 : (Polynomial.evalRingHom r).comp (algebraMap ℚ ℚ[X]) = RingHom.id ℚ :=
    RingHom.ext_rat _ _
  have e2 : (fun s => Polynomial.eval r (![p, q] s)) = ![p.eval r, q.eval r] := by
    funext i
    fin_cases i <;> rfl
  rw [e1, e2] at h2
  exact h2

def denominatorProduct2 (p : ℚ[X]) : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den

theorem denominator_product_pos (p : ℚ[X]) : 0 < denominatorProduct2 p :=
  Finset.prod_pos fun i _ => (p.coeff i).den_pos

theorem coeff_den_dvd_denominator_product (p : ℚ[X]) (i : ℕ) : (p.coeff i).den ∣ denominatorProduct2 p := by
  by_cases hi : i < p.natDegree + 1
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem eval_add_denominator_sub_eval_mem_int2 (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval ((n : ℚ) + D) - p.eval (n : ℚ) ∈ integerSubring := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Subring.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ : (D : ℤ) ∣ ((n : ℤ) + D) ^ i - (n : ℤ) ^ i := by
    simpa using sub_dvd_pow_sub_pow ((n : ℤ) + D) (n : ℤ) i
  obtain ⟨e, he⟩ := hD i
  have hm' : ((n : ℚ) + D) ^ i - (n : ℚ) ^ i = (D : ℚ) * m := by exact_mod_cast hm
  refine ⟨(p.coeff i).num * e * m, ?_⟩
  rw [← mul_sub, hm', he]
  simp only [eq_intCast, Int.cast_mul, Nat.cast_mul]
  rw [← Rat.mul_den_eq_num]
  push_cast
  ring

theorem eval_mem_int_iff_add_denominator2 (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval (n : ℚ) ∈ integerSubring ↔ p.eval ((n : ℚ) + D) ∈ integerSubring := by
  have h := eval_add_denominator_sub_eval_mem_int2 p D hD n
  rw [← sub_add_cancel (p.eval ((n : ℚ) + D)) (p.eval (n : ℚ)), add_mem_cancel_left h]

theorem eventually_eval_nonneg_or_eventually_neg2 (p : ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) ∨ ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) < 0 := by
  by_cases hdeg : 0 < p.degree
  · rcases le_or_gt 0 p.leadingCoeff with hc | hc
    · left
      exact ((Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hdeg hc).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)
    · right
      exact ((Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hdeg hc.le).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_lt_atBot 0)
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)]
    simp only [Polynomial.eval_C]
    rcases le_or_gt 0 (p.coeff 0) with hc | hc
    · exact Or.inl (Eventually.of_forall fun _ => hc)
    · exact Or.inr (Eventually.of_forall fun _ => hc)

theorem eventually_eval_nonneg_iff_add (p : ℚ[X]) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (0 ≤ p.eval (n : ℚ) ↔ 0 ≤ p.eval ((n : ℚ) + D)) := by
  have hs : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P n) → ∀ᶠ n in atTop, P (n + D) :=
    fun h => (tendsto_add_atTop_nat D).eventually h
  rcases eventually_eval_nonneg_or_eventually_neg2 p with h | h
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_true h1 h2
  · filter_upwards [h, hs h] with n h1 h2
    push_cast at h2
    exact iff_of_false (not_le.mpr h1) (not_le.mpr h2)

def CoveredBySection (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) (L : Finset (ℚ[X] × ℚ[X])) (n : ℕ) : Prop :=
  ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

theorem section_covers_iff_exists_integral_eval2 {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) (x : ℚ) (n : ℕ) (hx : x = n) :
    CoveredBySection f S L n ↔ ∃ l ∈ L, l.1.eval x ∈ integerSubring ∧ l.2.eval x ∈ integerSubring ∧
      (l.1.eval x, l.2.eval x) ∈ S := by
  subst hx
  constructor
  · rintro ⟨l, hl, z, hzLeS, -, hz⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    exact ⟨l, hl, ⟨z.1, by simp [h1]⟩, ⟨z.2, by simp [h2]⟩, hz ▸ hzLeS⟩
  · rintro ⟨l, hl, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    simp only [eq_intCast] at ha hb
    refine ⟨l, hl, (a, b), by simpa [ha, hb] using hS, ?_, by simp [ha, hb]⟩
    have := ev_section_eq_self2 (hL l hl) (n : ℚ)
    rw [← ha, ← hb] at this
    exact this

theorem section_coverage_eventually_periodic2 {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hS : S = firstQuadrant ∨ S = Set.univ) (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) :
    ∃ D n₁ : ℕ, 0 < D ∧ ∀ n, n₁ ≤ n → ∀ k : ℕ, (CoveredBySection f S L n ↔ CoveredBySection f S L (n + k * D)) := by
  let D := ∏ l ∈ L, (denominatorProduct2 l.1 * denominatorProduct2 l.2)
  have hD : 0 < D := Finset.prod_pos fun l _ => Nat.mul_pos (denominator_product_pos _) (denominator_product_pos _)
  have hDenDvd : ∀ l ∈ L, ∀ i, (l.1.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_dvd_denominator_product l.1 i).trans ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have hDvdAux : ∀ l ∈ L, ∀ i, (l.2.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_dvd_denominator_product l.2 i).trans ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have hRealization : ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, ((l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S ↔
      (l.1.eval ((n : ℚ) + D), l.2.eval ((n : ℚ) + D)) ∈ S) := by
    rcases hS with rfl | rfl
    · rw [eventually_all_finset]
      intro l _
      filter_upwards [eventually_eval_nonneg_iff_add l.1 D, eventually_eval_nonneg_iff_add l.2 D] with n h1 h2
      simp only [firstQuadrant, Set.mem_ofPred_eq]
      rw [h1, h2]
    · exact Eventually.of_forall fun n l _ => by simp
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hRealization
  refine ⟨D, n₁, hD, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    have hnk : n₁ ≤ n + k * D := le_trans hn (Nat.le_add_right _ _)
    rw [section_covers_iff_exists_integral_eval2 hL _ _ rfl, section_covers_iff_exists_integral_eval2 hL (((n +
        k * D : ℕ) : ℚ) + D) (n + (k + 1) * D)
      (by push_cast; ring)]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [eval_mem_int_iff_add_denominator2 l.1 D (hDenDvd l hl), eval_mem_int_iff_add_denominator2 l.2 D (hDvdAux l hl), hn₁ _ hnk l hl]

end SectionPeriodicity

end ArithmeticCore.Deduction2.BinaryValues2
