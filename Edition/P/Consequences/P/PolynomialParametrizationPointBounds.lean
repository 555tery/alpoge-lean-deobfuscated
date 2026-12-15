/- Reading edition
Combines degree bounds for polynomial substitution with a parametrized point count and
growth estimates to transfer a counting bound to a lifted function.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open Polynomial ArithmeticCore.V.Vojta

namespace IntegralPointBound

theorem natDegree_aeval_le {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) {D : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ D) : (MvPolynomial.aeval p F).natDegree ≤ F.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  calc _ ≤ (∏ i ∈ d.support, p i ^ d i).natDegree := by
        rw [Polynomial.algebraMap_eq]; exact natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ d.support, (p i ^ d i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i * D :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hp i))
    _ = (d.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ F.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)

theorem eval_aeval3 {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) (r : ℚ) :
    (MvPolynomial.aeval p F).eval r = MvPolynomial.aeval (fun i => (p i).eval r) F := by
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem aeval_comp2 {m : ℕ} (p : Fin m → ℚ[X]) (F : MvPolynomial (Fin m) ℚ) (q : ℚ[X]) :
    MvPolynomial.aeval (fun i => (p i).comp q) F = (MvPolynomial.aeval p F).comp q := by
  rw [comp_eq_aeval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [comp_eq_aeval]

theorem card_parametrized_points_le {m n D : ℕ} {I : Set (MvPolynomial (Fin m) ℚ)} {T : Finset (Fin m → ℤ)}
    (p : Fin m → ℚ[X]) (hI : ∀ F ∈ I, F.totalDegree ≤ n) (hp : ∀ i, (p i).natDegree ≤ D)
    (hT : ∀ x ∈ T, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ OnPolynomialCurve I x)
    (hs : ∀ x ∈ T, ∃ s : ℤ, ∀ i, (p i).eval (s : ℚ) = x i) : T.card ≤ n * D + 1 := by
  classical
  refine not_lt.1 fun hlt => ?_
  choose! s hs using hs
  have inj : Function.Injective fun x : T => (s x : ℚ) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine Subtype.ext (funext fun i => ?_)
    have e : ((x i : ℤ) : ℚ) = y i := by
      rw [← hs x hx i, ← hs y hy i]
      exact congrArg (p i).eval hxy
    exact_mod_cast e
  have zero : ∀ F ∈ I, MvPolynomial.aeval p F = 0 := fun F hF => by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj (fun x => ?_) ?_
    · rw [eval_aeval3]
      simp only [hs x.1 x.2]
      exact (hT x.1 x.2).1 F hF
    · rw [Fintype.card_coe]
      have := (natDegree_aeval_le p F hp).trans (Nat.mul_le_mul_right D (hI F hF))
      omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have hpos : 0 < (p i).natDegree := by
    by_contra h0
    have ex := hs x hx i
    have hScale8 := hs y hy i
    rw [eq_C_of_natDegree_eq_zero (p := p i) (by omega), eval_C] at ex hScale8
    exact hi (by exact_mod_cast ex.symm.trans hScale8)
  refine (hT x hx).2 ⟨fun j => (p j).comp (X + C (s x : ℚ)), ⟨i, ?_⟩, fun j => ?_, fun F hF => ?_⟩
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact hpos
  · simp [eval_comp, hs x hx j]
  · rw [aeval_comp2, zero F hF, zero_comp]

theorem expLe {X : ℝ} (hX : 1 ≤ X) (n : ℕ) :
    Real.exp (max 1 (Real.log X) / (n + 1)) ≤ 3 * X ^ (1 / (n + 1) : ℝ) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hIndexJ : max 1 (Real.log X) ≤ 1 + Real.log X := max_le (by linarith) (by linarith)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith
  have h2 : max 1 (Real.log X) / (n + 1) ≤ (1 + Real.log X) / (n + 1) := div_le_div_of_nonneg_right hIndexJ hn.le
  have h3 : (1 + Real.log X) / (n + 1) = 1 / (n + 1) + Real.log X * (1 / (n + 1)) := by ring
  rw [Real.rpow_def_of_pos (by linarith)]
  calc Real.exp (max 1 (Real.log X) / (n + 1)) ≤ Real.exp (1 + Real.log X * (1 / (n + 1))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (Real.log X * (1 / (n + 1))) := Real.exp_add _ _
    _ ≤ 3 * Real.exp (Real.log X * (1 / (n + 1))) := by
        gcongr
        linarith [Real.exp_one_lt_d9]

theorem three_mul_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 3 * G n ≤ G' n :=
  hG.le (i := 3) (hG.1.val_prod_le_add (i := 2) ((by norm_num : 3 ≤ 1000).trans (hG.1.thousand_le_iterate n))
    (hG.1.up (i := 1) (by simp) (by norm_num))) (by norm_num)

theorem growth_mul_point_bound_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G n * (n * G n + 1) ≤ G' n := by
  have h1 : G n ≤ G^[1] n := by simp
  have h2 : n * G n ≤ G^[2] n := hG.1.val_prod_le_add (hG.1.le_growth_iterate 1 n) h1
  have h3 : n * G n + 1 ≤ G^[3] n :=
    hG.1.val_add_le h2 ((by norm_num : 1 ≤ 1000).trans (hG.1.thousand_le_iterate n))
  exact hG.le (hG.1.val_prod_le_add (hG.1.up h1 (by norm_num)) h3) (by norm_num)

end IntegralPointBound

open IntegralPointBound in
theorem point_bound_of_thin_and_space (thin : BoundedIntegralReduction) (G G' : ℕ →
    ℕ) (hG : ArithmeticCore.V.Vojta.Lift G G') (space : AffinePointDichotomy G) :
    IntegralPointBound G' := by
  intro n m hm X hX I T hI hdim hT
  have hPowBound8 : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have hGCube : (3 * G n : ℝ) ≤ G' n := by exact_mod_cast three_mul_le_lift hG n
  have hGFourth : ((G n * (n * G n + 1) : ℕ) : ℝ) ≤ G' n := by exact_mod_cast growth_mul_point_bound_le_lift hG n
  have hGNonneg : (0 : ℝ) ≤ G n := by positivity
  have key : ∀ k : ℕ, (k : ℝ) ≤ G' n → (k : ℝ) ≤ G' n * X ^ (1 / (n + 1) : ℝ) := fun k hk =>
    hk.trans (le_mul_of_one_le_right (by positivity) hPowBound8)
  rcases m with _ | m
  · have hle : T.card ≤ 1 := Finset.card_le_one.2 fun x _ y _ => funext fun i => i.elim0
    have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (2 : ℝ) ≤ G n := by exact_mod_cast (hG.1.add_two_le_growth n).trans' (by omega)
    exact key _ (by linarith)
  obtain ⟨I', h, hh, hTransfer26, hThin, hZeroTerm⟩ := thin n (m + 1) I hI hdim
  have hJAux4 : X ≤ Real.exp (max 1 (Real.log X)) :=
    (Real.exp_log (by linarith)).symm.le.trans (Real.exp_le_exp.2 (le_max_right _ _))
  rcases space n m (max 1 (Real.log X)) h I' T (by omega) (le_max_left _ _) hh hTransfer26 hThin
      (fun x hx => ⟨fun i => ((hT x hx).1 i).trans hJAux4, hZeroTerm x (hT x hx).2.1⟩) with
    hFew | ⟨p, T', hsub, hcard, hIndexWeightEq, growthLabelVertex⟩
  · calc (T.card : ℝ) ≤ G n * Real.exp (max 1 (Real.log X) / (n + 1)) := hFew
      _ ≤ G n * (3 * X ^ (1 / (n + 1) : ℝ)) := mul_le_mul_of_nonneg_left (expLe hX n) hGNonneg
      _ = 3 * G n * X ^ (1 / (n + 1) : ℝ) := by ring
      _ ≤ G' n * X ^ (1 / (n + 1) : ℝ) := mul_le_mul_of_nonneg_right hGCube (by positivity)
  · have hT' : T'.card ≤ n * G n + 1 := card_parametrized_points_le p hI hIndexWeightEq
      (fun x hx => (hT x (hsub hx)).2) fun x hx => (growthLabelVertex x hx).imp fun _ hs => hs.2
    exact key _ (le_trans (by exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ hT')) hGFourth)

end ArithmeticResults.IntegralPointCounting
