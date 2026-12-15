/- Reading edition
Defines forward-step relative height propositions and proves quotient height, root height,
and bounded polynomial kernel estimates after a forward step via coefficient L1 norms and
logarithmic height bounds.
-/

import P.Vojta.E.EffectivePointModelRequirements
import P.Vojta.H.HomogenizationAndRootHeightBounds
import P.Vojta.H.HeightOfNormalizedPolynomialCoefficients
import P.Vojta.K.KernelRelationsAndPrimeLifting

section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

def QuotientHeightBoundAfterForwardStep : Prop := holdsAfterForwardStep QuotientHeightBound

def ImplicitDerivativeHeightBoundAfterForwardStep : Prop := holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound

def BoundedPolynomialKernelAfterForwardStep : Prop := holdsAfterForwardStep boundedLinearSolution

def BoundedInverseAtRootAfterForwardStep : Prop := holdsAfterForwardStep BoundedInverseAtRoot

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Bounded2 StatementData NumberField Height MvPolynomial Module

private def coeffAbsSum7 {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem coeff_abs_sum_eq_sum_of_support_subset7 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : coeffAbsSum7 P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem coeff_abs_sum_add_le10 {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum7 (P + Q) ≤ coeffAbsSum7 P + coeffAbsSum7 Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeff_abs_sum_eq_sum_of_support_subset7 (P + Q) (support_add), coeff_abs_sum_eq_sum_of_support_subset7 P Finset.subset_union_left,
    coeff_abs_sum_eq_sum_of_support_subset7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem coeff_abs_sum_sum_le7 {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    coeffAbsSum7 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, coeffAbsSum7 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffAbsSum7]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (coeff_abs_sum_add_le10 _ _).trans (by linarith)

private theorem coeff_abs_sum_monomial7 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffAbsSum7 (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [coeffAbsSum7, hc]
  · simp [coeffAbsSum7, support_monomial, hc, coeff_monomial]

private theorem coeff_abs_sum_homogenize_to_degree_le {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    coeffAbsSum7 (homogenizeToDegree5 D b) ≤ coeffAbsSum7 b := by
  classical
  refine (coeff_abs_sum_sum_le7 _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, coeff_abs_sum_monomial7]

private theorem log_height_le_sum_log_height_single2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (log_height_le_sum_log_height_single (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_quotient_le_of_bounded {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) (hqPos2 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => homogenizeToDegree5 g (![p, q] j)
  have hb : ∀ j, Bounded2 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (is_homogeneous_homogenize_to_degree2 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have hValEq14 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, eval_homogenize_at_one]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (coeff_abs_sum_homogenize_to_degree_le g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold coeffAbsSum7
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := max_mul_height_bound_le_pow_finrank (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have hLogBound : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_le_sum_log_height_single2 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff hqPos2, mul_comm, hx]
  rw [hValEq14] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem le_base_growth (a b : ℕ) : b ≤ baseGrowth a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem quotient_height_bound_after_forward_step : QuotientHeightBoundAfterForwardStep := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, hqPos2, hx⟩
  have auxiliaryBlockCompatibility : ∀ b, id b ≤ G b := fun b => (le_base_growth a b).trans (hs.1.2 b)
  have hGLe : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_quotient_le_of_bounded w hp hq hqPos2 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hLogTwoLeOne) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hGLe (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open StatementData NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

namespace ImplicitDerivativeHeightBound

variable {F : Type} [Field F] [NumberField F]

theorem log_height_zero_one_neg_one : logHeight (![0, 1, -1] : Fin 3 → F) = 0 := by
  rw [logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_neg,
      logHeight₁_one]

theorem prod_fin_ite_lt_eq_pow {M : Type} [CommMonoid M] (a : M) {k g : ℕ} (hk : k ≤ g) :
    ∏ i : Fin g, (if (i : ℕ) < k then a else 1) = a ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then a else 1) g, Finset.prod_ite,
      Finset.prod_const_one,
    mul_one, Finset.prod_const]
  have h : (Finset.range g).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

theorem log_height_one_monomials_le {τ ι : Type} [Fintype τ] [Fintype ι] (w : τ → F) (g : ℕ)
    (m : ι → τ →₀ ℕ)
    (hm : ∀ i l, m i l ≤ g) :
    logHeight (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) ≤ g * ∑ l,
        logHeight₁ (w l) := by
  classical
  let x : τ × Fin g → Fin 2 → F := fun a => ![w a.1, 1]
  let f : Option ι → τ × Fin g → Fin 2 :=
    fun o => o.elim (fun _ => 1) fun i a => if (a.2 : ℕ) < m i a.1 then 0 else 1
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 1)
  have he : (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) =
      (fun I : τ × Fin g → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [x, f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f, x, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← prod_fin_ite_lt_eq_pow (w l) (hm i l)]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
  rw [he]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq hx, Fintype.sum_prod_type]
  simp [x, ← logHeight₁_eq_logHeight, Finset.mul_sum]

theorem log_height_aeval_le_of_bounded5 {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * ((g + 1) * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let v : Option (Σ m : P.support, Fin (P.coeff m).natAbs) → F :=
    fun o => o.elim 1 fun i => ∏ l, w l ^ (i.1 : τ →₀ ℕ) l
  let c : Fin 2 × Option (Σ m : P.support, Fin (P.coeff m).natAbs) → Fin 3 := fun indexPair =>
    indexPair.2.elim (if indexPair.1 = 0 then 0 else 1) fun i => if indexPair.1 =
        0 then (if 0 < P.coeff i.1 then 1 else 2) else 0
  let A := (![0, 1, -1] : Fin 3 → F) ∘ c
  have hA : logHeight A ≤ 0 := (logHeight_comp_le _ _).trans (log_height_zero_one_neg_one (F := F)).le
  have hIndexWeightEq (i : Σ m : P.support, Fin (P.coeff m).natAbs) (l : τ) : (i.1 : τ →₀ ℕ) l ≤ g :=
    ((Finsupp.le_degree l (i.1 : τ →₀ ℕ)).trans (le_totalDegree i.1.2)).trans hP.1
  have hLogHeightBound : logHeight v ≤ g * ∑ l, logHeight₁ (w l) := log_height_one_monomials_le w g _ hIndexWeightEq
  have hSignedCoeffTerm (m : τ →₀ ℕ) (hm : m ∈ P.support) :
      (P.coeff m).natAbs • ((if 0 < P.coeff m then (1 : F) else -1) * ∏ l, w l ^ m l) =
        (P.coeff m : F) * ∏ l, w l ^ m l := by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_natAbs]
    have h0 : P.coeff m ≠ 0 := mem_support_iff.mp hm
    split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) h0), Int.cast_neg, neg_mul_neg, mul_one]
  have hsum : aeval w P = ∑ m ∈ P.support, (P.coeff m : F) * ∏ l, w l ^ m l := by
    simp [aeval_def, eval₂_eq']
  have hAv : (fun j => ∑ i, A (j, i) * v i) = ![aeval w P, 1] := by
    funext j
    fin_cases j
    · simp only [Fintype.sum_option, Fintype.sum_sigma, A, c, v, Function.comp_apply]
      simp [hsum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hSignedCoeffTerm i i.2]
      split_ifs <;> simp
    · simp [Fintype.sum_option, A, c, v]
  have hcard : Real.log (Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs))) ≤
      (g + 1) * Real.log 2 := by
    have h1 : Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs)) ≤ 2 ^ (g + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort P.support fun m => (P.coeff m).natAbs, pow_succ]
      have := hP.2
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
    rw [show ((g : ℝ) + 1) * Real.log 2 =
        Real.log (2 ^ (g + 1)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h1)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  rw [logHeight₁_eq_logHeight, ← hAv]
  refine (logHeight_linearMap_apply_le A v).trans ?_
  rw [totalWeight_eq_finrank]
  nlinarith [mul_le_mul_of_nonneg_left hcard hd]

theorem two_mul_succ_sq_add_one_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) : 2 * (g + 1) ^ 2 + 1 ≤ G' g := by
  have he : 3 ≤ (a + 10) ^ 2 := (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hf (b : ℕ) : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := by
    have := h.1.2 b
    rwa [baseGrowth] at this
  have hCubeLeG : (g + 2) ^ 3 ≤ G g :=
    ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) he)).trans (hf g)
  have auxiliaryBlockCompatibility : id ≤ G := fun b =>
    (Nat.le_add_left b (a + 2)).trans ((Nat.le_self_pow (by positivity) _).trans
        (by simpa [add_assoc, add_comm, add_left_comm] using hf b))
  have hG : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 8 (G g)
  have hc : 2 * (g + 1) ^ 2 + 1 ≤ (g + 2) ^ 3 := by
    rw [show (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g +
        8 by ring, show (g + 1) ^ 2 = g ^ 2 + 2 * g + 1 by ring]
    omega
  exact hc.trans (hCubeLeG.trans (hG.trans (h.2 g)))

end ImplicitDerivativeHeightBound

open ImplicitDerivativeHeightBound in
theorem implicit_derivative_height_bound_forward : ImplicitDerivativeHeightBoundAfterForwardStep := by
  intro a G G' hGrowth3 g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, hPEqMap⟩ : ∃ p : Polynomial F, p = R.map (aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = aeval w (R.coeff j) := fun j => by
    rw [hPEqMap, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [hPEqMap, Polynomial.eval_map]
    exact hx
  have hIndexWeightEq : p.natDegree ≤ g := by
    rw [hPEqMap]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hH : ∑ l, logHeight₁ (w l) = (finrank ℚ F : ℝ) * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ht]
    field_simp
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ =>
      div_nonneg (zero_le_logHeight₁ _) hd.le
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := ∑ l, ht (w l)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hLogTwoLeOne2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set B := d * ((g + 1) * Real.log 2) + g * (d * S)
  have hValEq14 : ∀ j, logHeight₁ (p.coeff j) ≤ B := fun j => by
    have h := log_height_aeval_le_of_bounded5 w (hR.2 j)
    rw [hH] at h
    rw [hcoeff]
    exact h
  have hquot : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤ 2 * B := fun j => by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    have h2 : logHeight₁ p.leadingCoeff ≤ B := hValEq14 p.natDegree
    linarith [hValEq14 j]
  have hB : 0 ≤ B := by positivity
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (2 * B) := by
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), 2 * B := Finset.sum_le_sum fun e _ => hquot e
      _ = (p.natDegree + 1) * (2 * B) := by simp
      _ ≤ (g + 1) * (2 * B) := by
          gcongr
  have hBoundedV := ArithmeticCore.V.Bounded2.root_height_bound2 F p x hp hpx
  have hFormulaV := ArithmeticCore.V.Bounded2.ExplicitInequalities2.ImplicitDerivativeHeightFromQuotient.log_height_coeff_le_sum_normalized p hp
  have hc : (2 * ((g : ℝ) + 1) ^ 2 + 1) ≤ G' g := by exact_mod_cast two_mul_succ_sq_add_one_le_forward_growth hGrowth3 g
  show logHeight₁ x / d ≤ _
  rw [div_le_iff₀ hd]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have key : (g + 1) * (2 * B) + d * Real.log 2 ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := by
    simp only [B]
    have h1 : (g : ℝ) * S ≤ (g + 1) * S := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hLogTwoLeOne2 hd.le, mul_nonneg hd.le hS, mul_nonneg hg hS,
      mul_nonneg (mul_nonneg hd.le hS) hg, mul_nonneg hd.le hL, mul_nonneg (mul_nonneg hd.le hL) hg,
      mul_nonneg (mul_nonneg (mul_nonneg hd.le hL) hg) hg,
          mul_nonneg (mul_nonneg (mul_nonneg hd.le hS) hg) hg]
  calc logHeight₁ x ≤ (g + 1) * (2 * B) + d * Real.log 2 := by linarith
    _ ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := key
    _ ≤ G' g * (1 + S) * d := by gcongr
end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.HeightBounds3.SubstMap.KernelBoundOfHeightEstimate
open Fintype (card)

namespace boundedLinearSolution

theorem le_growth_of_admissible {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem le_growth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_growth_of_admissible hG _)

theorem mul_self_add_self_le_base_growth (a g : ℕ) : g * (g + g) ≤ baseGrowth a g := by
  unfold baseGrowth
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem mul_self_add_self_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have hGLeIterate : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (le_growth_iterate h.1 8 g)
  exact (mul_self_add_self_le_base_growth a g).trans ((h.1.2 g).trans (hGLeIterate.trans (h.2 g)))

end boundedLinearSolution

open boundedLinearSolution in
theorem bounded_polynomial_kernel_after_forward_step : BoundedPolynomialKernelAfterForwardStep := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA hAux
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hMapSpec, hDecomp⟩ := Size2.BoundedLinearSolution.exists_nonsingular_minor_spanning_rows2 M
  have he := injective_of_det_ne_zero M hMapSpec
  obtain ⟨l₀, hl₀⟩ := exists_not_mem_range_of_kernel_nonzero M hMapSpec hAux
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    cramerVector e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hMapDet : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = cramerVector e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [map_cramerVector]
    congr 1
    · funext k
      simp only [Function.comp_apply, hMapDet]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hMapDet]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_self_add_self_le_forward_growth hS g)
  have hDetBounded : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
      Bounded2 (G' g) N.det := fun N hN =>
    PolynomialBoundProperties.polynomial_bound_mono (by simpa using hsize) (PolynomialBoundProperties.bounded_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, cramerVector, Pi.add_apply, he.extend_apply, Pi.single_apply, hNonzero, ↓reduceIte,
          add_zero]
      refine hDetBounded _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, cramerVector, Pi.add_apply,
          Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact PolynomialBoundProperties.bounded_neg2 (hDetBounded _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact PolynomialBoundProperties.bounded_zero _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [cramerVector, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hMapSpec
  · have h := sum_mul_cramerVector_eq_zero M he l₀ hDecomp m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end
