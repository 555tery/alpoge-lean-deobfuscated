/- Reading edition
Combines periodic integrality and eventual sign stability of polynomial sections with
counting estimates to control natural numbers missed by those sections.
-/

import P.Arithmetic.A.AngularSectorPackingFramework

noncomputable section
namespace ArithmeticCore.Deduction2.SectorPacking2
open MvPolynomial Filter Topology ArithmeticCore.Deduction2.BinaryValues2 ArithmeticCore.Deduction2.sourceSectorPacking
open scoped Polynomial

namespace PolynomialSections

abbrev integerSubring : Subring ℚ := (Int.castRingHom ℚ).range

theorem eval_polynomial_section {f : BinaryPolynomial2} {p q : ℚ[X]} (h : aeval ![p, q] f = Polynomial.X) (r : ℚ) :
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

theorem eval_shift_sub_mem_integer_subring (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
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

theorem eval_integral_iff_shift (p : ℚ[X]) (D : ℕ) (hD : ∀ i, (p.coeff i).den ∣ D) (n : ℕ) :
    p.eval (n : ℚ) ∈ integerSubring ↔ p.eval ((n : ℚ) + D) ∈ integerSubring := by
  have h := eval_shift_sub_mem_integer_subring p D hD n
  rw [← sub_add_cancel (p.eval ((n : ℚ) + D)) (p.eval (n : ℚ)), add_mem_cancel_left h]

theorem polynomial_eventually_fixed_sign (p : ℝ[X]) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℝ)) ∨ ∀ᶠ n : ℕ in atTop, p.eval (n : ℝ) < 0 := by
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

theorem eventually_iff_shift_of_stable {Q : ℕ → Prop}
    (h : (∀ᶠ n in atTop, Q n) ∨ ∀ᶠ n in atTop, ¬ Q n) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Q n ↔ Q (n + D)) := by
  have hs : ∀ {P : ℕ → Prop}, (∀ᶠ n in atTop, P n) → ∀ᶠ n in atTop, P (n + D) :=
    fun h => (tendsto_add_atTop_nat D).eventually h
  rcases h with h | h
  · filter_upwards [h, hs h] with n h1 h2
    exact iff_of_true h1 h2
  · filter_upwards [h, hs h] with n h1 h2
    exact iff_of_false h1 h2

theorem eval_map_rat_cast (p : ℚ[X]) (x : ℚ) :
    (p.map (Rat.castHom ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (Rat.castHom ℝ) x

theorem eval_pair_mem_iff_nonneg (α : ℝ) (l : ℚ[X] × ℚ[X]) (x : ℚ) :
    (l.1.eval x, l.2.eval x) ∈ slopeSector α ↔
      0 ≤ (l.2.map (Rat.castHom ℝ)).eval (x : ℝ) ∧
        0 ≤ (Polynomial.C α * l.1.map (Rat.castHom ℝ) - l.2.map (Rat.castHom ℝ)).eval (x : ℝ) := by
  simp only [slopeSector, Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, eval_map_rat_cast, sub_nonneg, Rat.cast_nonneg]

theorem piece_membership_eventually_stable (p : UnimodularSectorPiece) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set) ∨
      ∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∉ p.set := by
  have key : ∀ n : ℕ, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set ↔
      0 ≤ ((Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
          (Rat.castHom ℝ)).eval (n : ℝ) ∧
        0 ≤ (Polynomial.C p.α * (Polynomial.C (p.a : ℚ) * l.1 + Polynomial.C (p.b : ℚ) * l.2).map
          (Rat.castHom ℝ) - (Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
          (Rat.castHom ℝ)).eval (n : ℝ) := fun n => by
    have h := eval_pair_mem_iff_nonneg p.α (Polynomial.C (p.a : ℚ) * l.1 + Polynomial.C (p.b : ℚ) * l.2,
      Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2) (n : ℚ)
    rw [Rat.cast_natCast] at h
    rw [← h]
    simp only [UnimodularSectorPiece.set, Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
  rcases polynomial_eventually_fixed_sign ((Polynomial.C (p.c : ℚ) * l.1 + Polynomial.C (p.d : ℚ) * l.2).map
      (Rat.castHom ℝ)) with h1 | h1
  · rcases polynomial_eventually_fixed_sign (Polynomial.C p.α * (Polynomial.C (p.a : ℚ) * l.1 +
        Polynomial.C (p.b : ℚ) * l.2).map (Rat.castHom ℝ) - (Polynomial.C (p.c : ℚ) * l.1 +
        Polynomial.C (p.d : ℚ) * l.2).map (Rat.castHom ℝ)) with h2 | h2
    · exact Or.inl (by filter_upwards [h1, h2] with n a b using (key n).2 ⟨a, b⟩)
    · exact Or.inr (by filter_upwards [h2] with n b using fun h => (not_le.2 b) ((key n).1 h).2)
  · exact Or.inr (by filter_upwards [h1] with n a using fun h => (not_le.2 a) ((key n).1 h).1)

theorem piece_union_eventually_stable (P : List UnimodularSectorPiece) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, ∃ p ∈ P, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set) ∨
      ∀ᶠ n : ℕ in atTop, ¬ ∃ p ∈ P, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ p.set := by
  induction P with
  | nil => exact Or.inr (Eventually.of_forall fun _ => by simp)
  | cons p P ih =>
    rcases piece_membership_eventually_stable p l with h | h
    · exact Or.inl (by filter_upwards [h] with n hn using ⟨p, List.mem_cons_self, hn⟩)
    rcases ih with h' | h'
    · exact Or.inl (by
        filter_upwards [h'] with n ⟨q, hq, hn⟩ using ⟨q, List.mem_cons_of_mem _ hq, hn⟩)
    · refine Or.inr ?_
      filter_upwards [h, h'] with n hn hn'
      rintro ⟨q, hq, hBranchBound⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hn hBranchBound
      · exact hn' ⟨q, hq, hBranchBound⟩

theorem set_membership_eventually_stable {S : Set (ℚ × ℚ)} (hS : HasUnimodularSectorCover S) (l : ℚ[X] × ℚ[X]) :
    (∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S) ∨
      ∀ᶠ n : ℕ in atTop, (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∉ S := by
  obtain ⟨P, -, hP⟩ := hS
  simp only [hP]
  exact piece_union_eventually_stable P l

def representedBySection (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) (L : Finset (ℚ[X] × ℚ[X])) (n : ℕ) : Prop :=
  ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

theorem represented_iff_integral_section {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) (x : ℚ) (n : ℕ) (hx : x = n) :
    representedBySection f S L n ↔ ∃ l ∈ L, l.1.eval x ∈ integerSubring ∧ l.2.eval x ∈ integerSubring ∧
      (l.1.eval x, l.2.eval x) ∈ S := by
  subst hx
  constructor
  · rintro ⟨l, hl, z, hzLeS, -, hz⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hz
    exact ⟨l, hl, ⟨z.1, by simp [h1]⟩, ⟨z.2, by simp [h2]⟩, hz ▸ hzLeS⟩
  · rintro ⟨l, hl, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩
    simp only [eq_intCast] at ha hb
    refine ⟨l, hl, (a, b), by simpa [ha, hb] using hS, ?_, by simp [ha, hb]⟩
    have := eval_polynomial_section (hL l hl) (n : ℚ)
    rw [← ha, ← hb] at this
    exact this

theorem section_representation_periodic {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} (hS : HasUnimodularSectorCover S)
    {L : Finset (ℚ[X] × ℚ[X])}
    (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) :
    ∃ D n₁ : ℕ, 0 < D ∧ ∀ n, n₁ ≤ n → ∀ k : ℕ, (representedBySection f S L n ↔ representedBySection f S L (n + k * D)) := by
  let D := ∏ l ∈ L, (denominatorProduct2 l.1 * denominatorProduct2 l.2)
  have hD : 0 < D := Finset.prod_pos fun l _ => Nat.mul_pos (denominator_product_pos _) (denominator_product_pos _)
  have hDenDvd : ∀ l ∈ L, ∀ i, (l.1.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_dvd_denominator_product l.1 i).trans ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have hDvdAux : ∀ l ∈ L, ∀ i, (l.2.coeff i).den ∣ D := fun l hl i =>
    (coeff_den_dvd_denominator_product l.2 i).trans ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hl))
  have hRealization : ∀ᶠ n : ℕ in atTop, ∀ l ∈ L, ((l.1.eval (n : ℚ), l.2.eval (n : ℚ)) ∈ S ↔
      (l.1.eval ((n : ℚ) + D), l.2.eval ((n : ℚ) + D)) ∈ S) := by
    rw [eventually_all_finset]
    intro l _
    filter_upwards [eventually_iff_shift_of_stable (set_membership_eventually_stable hS l) D] with n h
    push_cast at h
    exact h
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hRealization
  refine ⟨D, n₁, hD, fun n hn k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih]
    have hnk : n₁ ≤ n + k * D := le_trans hn (Nat.le_add_right _ _)
    rw [represented_iff_integral_section hL _ _ rfl, represented_iff_integral_section hL (((n + k * D : ℕ) : ℚ) + D) (n + (k + 1) * D)
      (by push_cast; ring)]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [eval_integral_iff_shift l.1 D (hDenDvd l hl), eval_integral_iff_shift l.2 D (hDvdAux l hl), hn₁ _ hnk l hl]

open Classical in
theorem missed_section_count_le {f H : BinaryPolynomial2} {S : Set (ℚ × ℚ)} {δ C C' : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hSp : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N ^ (1 - δ))
    (hRestrict : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ,
      val H z = 0 ∧ val f z = r ∧ ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
      (T.card : ℝ) ≤ C' * N ^ (1 / 2 : ℝ))
    (imported_bound_spec : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range (N + 1)).filter fun n => ¬ representedBySection f S L n).card : ℝ) ≤
      C * (N : ℝ) ^ (1 - δ) + C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
  choose z hzLeS hzf using imported_bound_spec
  set M := (Finset.range (N + 1)).filter fun n => ¬ representedBySection f S L n with hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ∀ n ∈ M, |((val f (z n) : ℚ) : ℝ)| ≤ N := fun n hn => by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hzf n, Rat.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.mp h
  have hA : ((M.filter fun n => ¬ val H (z n) = 0).card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
    have hinj : Set.InjOn z (M.filter fun n => ¬ val H (z n) = 0) := fun a _ b _ hab => by
      have h := (hzf a).symm.trans ((congrArg (val f) hab).trans (hzf b))
      exact_mod_cast h
    rw [← Finset.card_image_of_injOn hinj]
    refine hSp N hN' _ fun w hw => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hMBound7, hH⟩ := Finset.mem_filter.mp hn
    exact ⟨hzLeS n, hH, hle n hMBound7⟩
  have hB : ((M.filter fun n => val H (z n) = 0).card : ℝ) ≤ C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have e := Finset.card_image_of_injective (M.filter fun n => val H (z n) = 0)
      (Nat.cast_injective (R := ℚ))
    rw [← e]
    refine hRestrict N hN' _ fun r hr => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hMBound7, hH⟩ := Finset.mem_filter.mp hn
    refine ⟨?_, z n, hH, hzf n, fun l hl heq =>
      (Finset.mem_filter.mp hMBound7).2 ⟨l, hl, z n, hzLeS n, hzf n, heq⟩⟩
    simpa [hzf n] using hle n hMBound7
  have e := Finset.card_filter_add_card_filter_not (s := M) (fun n => val H (z n) = 0)
  rw [← e]
  push_cast
  linarith

theorem sublinear_sum_eventually_lt_div (C C' δ P : ℝ) (hδ : 0 < δ) (hP : 0 < P) : ∃ x₀ : ℝ, ∀ N : ℝ, x₀ ≤ N →
    1 ≤ N → C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ) < N / P := by
  have ht : Tendsto (fun x : ℝ => |C| * x ^ (-δ) + |C'| * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).const_mul |C|).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |C'|)
    simpa using h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hP)))
  refine ⟨x₀, fun N hN h1 => ?_⟩
  have hNPos : 0 < N := by linarith
  have e1 : N ^ (1 - δ) = N * N ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hNPos, Real.rpow_one]
  have e2 : N ^ (1 / 2 : ℝ) = N * N ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hNPos.le (by norm_num)]
    norm_num
  calc C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ)
      ≤ |C| * N ^ (1 - δ) + |C'| * N ^ (1 / 2 : ℝ) := by
        gcongr <;> exact le_abs_self _
    _ = N * (|C| * N ^ (-δ) + |C'| * N ^ (-(1 / 2 : ℝ))) := by rw [e1, e2]; ring
    _ < N * P⁻¹ := mul_lt_mul_of_pos_left (hx₀ N hN) hNPos
    _ = N / P := (div_eq_mul_inv N P).symm

end PolynomialSections

open PolynomialSections in
theorem section_coverage_of_counting_bounds : SectorUnionSectionsFromCurveBound := by
  classical
  intro hRestrict f S hS hP hSp
  have imported_bound_spec : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n := fun n => by
    obtain ⟨z, hz, hzBound⟩ := hP.surjOn ⟨n, rfl⟩
    exact ⟨z, hz, hzBound⟩
  obtain ⟨H, δ, C, hH, hδ, hSpBound⟩ := hSp
  obtain ⟨L, C', hL, hRestrictBound2⟩ := hRestrict f H hH
  obtain ⟨D, n₁, hD, hper⟩ := section_representation_periodic hS hL
  refine ⟨L, ?_⟩
  by_contra hNonzero
  obtain ⟨m, hm, hAvoid⟩ : ∃ m, n₁ + 1 ≤ m ∧ ¬ representedBySection f S L m := by
    by_contra h
    exact hNonzero ⟨n₁ + 1, fun n hn => by_contra fun h' => h ⟨n, hn, h'⟩⟩
  obtain ⟨x₀, hx₀⟩ := sublinear_sum_eventually_lt_div C C' δ ((m : ℝ) + D) hδ (by positivity)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈x₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hNLeK⟩ : ∃ N : ℕ, N = m + k * D := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hbound := missed_section_count_le hSpBound hRestrictBound2 imported_bound_spec N hN1
  have hcard : k + 1 ≤ ((Finset.range (N + 1)).filter fun n => ¬ representedBySection f S L n).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (k + 1))
      (t := (Finset.range (N + 1)).filter fun n => ¬ representedBySection f S L n) (fun j => m + j * D)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ?_, fun h => hAvoid ((hper m (by omega) j).mpr h)⟩
        have : j * D ≤ k * D := Nat.mul_le_mul_right _ (by omega)
        change m + j * D < N + 1
        omega)
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hD (by simpa using hab))
    simpa using h
  have hLow4 : (N : ℝ) / ((m : ℝ) + D) ≤ k + 1 := by
    rw [div_le_iff₀ (by positivity), hNLeK]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m),
      (Nat.cast_nonneg (α := ℝ) D)]
  have hx : x₀ ≤ N := by
    have h1 : x₀ ≤ k := hk ▸ Nat.le_ceil x₀
    have h2 : k ≤ N := by
      rw [hNLeK]
      exact le_add_left (Nat.le_mul_of_pos_right k hD)
    exact h1.trans (by exact_mod_cast h2)
  have hUpper := hx₀ N hx (by exact_mod_cast hN1)
  have hCardCast :
      ((k : ℝ) + 1) ≤ (((Finset.range (N + 1)).filter fun n => ¬ representedBySection f S L n).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end ArithmeticCore.Deduction2.SectorPacking2
