/- Reading edition
Bounds rational polynomial evaluations after clearing denominators using coefficient sums
and coordinate heights, then combines these estimates with degree and derivation bounds.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.S.SmallAuxiliaryRelationsForDerivatives
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2)
open ArithmeticCore.V.AbcCriteria.Main9.sourceSiegel

private theorem bounded_mono58 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono58 hb hg, he⟩

private theorem ht_rat_nonneg4 (q : ℚ) : 0 ≤ ht q := by
  rw [rat_ht_eq_log_max_num_den2]; exact Real.log_natCast_nonneg _

private theorem admissible_mono5 {X : GaussianRayAgreement} {g g' e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.Admissible4 g' e' J := by
  unfold GaussianRayAgreement.Admissible4 GaussianRayAgreement.Size2 GaussianRayAgreement.CoordinateHeightBound GaussianRayAgreement.SmallHeight at h ⊢
  obtain ⟨hs, hT, hsAux7, hgen⟩ := h
  have hIndexJ : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans hsAux7.1
  have hgAux : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => alg_of_size_mono2 (hs.size.1 j) hg,
    fun l => alg_of_size_mono2 (hs.size.2.1 l) hg, fun i => alg_of_size_mono2 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hgAux hIndexJ),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hgAux hIndexJ)⟩,
    ⟨heR.trans hsAux7.1, fun k => (mul_le_mul_of_nonneg_right heR (ht_rat_nonneg4 _)).trans (hsAux7.2 k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 hf he)⟩

private theorem aeval_mem_and_val_aeval19 {K : Type} [Field K] (z : RationalPoint2 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_int_cast4 z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_add z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_mul z hp.1 (hu n), hp.2]⟩

private theorem cleared_aeval_bound_of_height {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    IsBoundedInteger ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine IsBoundedInteger.sum2 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have hAlphaBound2 : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hAlphaBound2 n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have hExp : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hAlphaBound2 n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, hExp]
  refine IsBoundedInteger.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (IsBoundedInteger.abelianProd _ _ _ fun n _ => ?_)
  exact (((IsBoundedInteger.natCast _).mono ((den_le_exp_height _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((bounded_integer_den_mul _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem lift_growth_bounds3 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.lowerTail g
  have e1_2 : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.le_growth_iterate 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.val_prod_le_add e1_2 g1
  have finiteness_branch_of_auxiliary_results : g + 1 + G g * g ≤ G^[3] g := h.val_add_le (h.up (j := 2) e1 (by norm_num)) e2
  have hMul2 : G g * (g + 1 + G g * g) ≤ G^[4] g := h.val_prod_le_add (h.up (j := 3) e1_2 (by norm_num)) finiteness_branch_of_auxiliary_results
  have hStep : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.val_prod_le_add hMul2 (h.up (j := 4) c1 (by norm_num))
  have hTwoLeIterate : 2 ≤ G^[5] g := by have := h.add_le_iterate 5 g; omega
  have hKeyAux : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.val_add_le hStep hTwoLeIterate
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.twice_pow_le e1 g1
  have hMulLe19 : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.val_prod_le_add hKeyAux (h.up (j := 6) p2 (by norm_num))
  have hProductLeIterate : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.val_prod_le_add (h.up (j := 7) g1 (by norm_num)) hMulLe19
  have s2 : g + (g + 1) ≤ G^[2] g := h.val_add_le g1 e1
  have hYNonneg4 : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.val_add_le (h.up (j := 7) s2 (by norm_num)) hMulLe19
  have hExpAux := h.val_add_le hYNonneg4 hProductLeIterate
  have hPowLeIterate := h.growth_le_step hExpAux
  have hPowLe34 := h.val_add_le (h.up (j := 10) e1 (by norm_num)) hPowLeIterate
  exact ⟨hL.le hMulLe19 (by norm_num), hL.le hPowLe34 (by norm_num), hL.le c1 (by norm_num)⟩

theorem evaluation_bound_of_degree_estimates : SiegelVanishingStep := by
  intro G G' hL values iterDerivsUpTo degree g
  classical
  obtain ⟨hkLeG, hbG, hMonoEq⟩ := lift_growth_bounds3 hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set finiteness_branch_of_auxiliary_results : ℕ := g + 1 + G g * g with hc3
  set entrywiseIn : ℕ := G g * finiteness_branch_of_auxiliary_results * c1 with hMLe3
  set k : ℕ := (entrywiseIn + 2) * (g + 1) ^ g with hk
  set frobeniusPower : ℕ := G (g + (g + 1) + k + g * k) with hCoeffBound2
  have hkReal : 0 < k := by positivity
  refine ⟨k, hkLeG, hkReal, fun X r v i J hStageBound hVanish hcomm => ?_⟩
  have hr : X.Size2 g ∧ X.CoordinateHeightBound g J ∧ X.SmallHeight (G' g) J ∧ ContainsAlgebraicElementsOfSize (G' g) X.y X.z := hStageBound
  have hAtomCount2 : Sized2 g X.toDerivationFrame X.y X.c X.w := hr.1
  have hIndexJ : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hIndexJ
  have hLogEq : r ≤ g := by
    have h1 := (iterDerivsUpTo X g (Fin r) v hr.1 hVanish).1
    have h2 := hAtomCount2.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 hVanish
  have hLocalRealizable : X.Admissible4 (G g) (G (G g)) J := admissible_mono5 hStageBound (hL.1.lowerTail g).le hMonoEq
  have hCompatAux2 : ContainsAlgebraicElementsOfSize (G (G g)) X.y X.z := hLocalRealizable.2.2.2
  have hVal2 : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨hCompatAux2 (u l) (alg_of_size_mono2 (hu l) (hL.1.lowerTail _).le),
      ((values X (G g) J).2 hLocalRealizable (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j then
      generated_app (v ∘ h.choose.2) (power2 (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      generated_app (v ∘ a) (power2 (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨count2 a j, (count_le_length2 a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = generated_app (v ∘ h.choose.2) (power2 (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, derivation_word_eq_of_counts_eq v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ finiteness_branch_of_auxiliary_results * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ frobeniusPower ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j
    · obtain ⟨P, hNatDegEq, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, hNatDegEq.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = finiteness_branch_of_auxiliary_results * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P hNatDegEq hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (finiteness_branch_of_auxiliary_results * k) with hΔ
  have hDiscNeZero : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (aeval_mem_and_val_aeval19 X.z u (fun l => (hVal2 l).1) (P e b)).2
  set B : ℝ := frobeniusPower + entrywiseIn * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, IsBoundedInteger (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (cleared_aeval_bound_of_height (P e b) _ (finiteness_branch_of_auxiliary_results * k) (c1 * J) (hNatDegEq e b) fun l => (hVal2 l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp frobeniusPower := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ frobeniusPower := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ frobeniusPower ≤ Real.exp 1 ^ frobeniusPower :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp frobeniusPower := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (finiteness_branch_of_auxiliary_results * k)) ≤ Real.exp (entrywiseIn * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hNReal : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (finiteness_branch_of_auxiliary_results : ℝ) * k * (c1 * J) := by positivity
      rw [hMLe3]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hNReal h0]
    calc _ ≤ Real.exp frobeniusPower * Real.exp (entrywiseIn * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have hScaleEq11 : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have hEstimate20 : (entrywiseIn + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) hLogEq)
    calc (entrywiseIn + 2) * (g * k) ^ r = (entrywiseIn + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (entrywiseIn + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have hCardFun : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have hCardSource : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos hkReal _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (entrywiseIn * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have hEval2 : ((entrywiseIn : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast hEstimate20
    have hRBound : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hkBound5 : (1 : ℝ) ≤ k := by exact_mod_cast hkReal
    have hlog : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ hLogEq
      have h3 : 0 ≤ Real.log k := Real.log_nonneg hkBound5
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have hSumLeJ : (g : ℝ) + 1 + frobeniusPower ≤ J := by
      have : ((g + 1 + frobeniusPower : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have hkNotMem : 0 ≤ (k : ℝ) * J := by positivity
    have hDen4 : (0 : ℝ) ≤ frobeniusPower := Nat.cast_nonneg _
    have hAbsBound : ((g : ℝ) + 1) * k + frobeniusPower ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left hSumLeJ (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right hkBound5 hDen4]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((entrywiseIn : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((entrywiseIn : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' hRBound
      _ = ((entrywiseIn : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) hkNotMem
  obtain ⟨t, hPos12, htBound, htBound5⟩ := exists_small_integer_kernel_vector M B (k * J) hB0 hMb
    (by rw [hCardFun, hCardSource]; exact hlt) (by rw [hCardFun, hCardSource]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => hPos12 (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [placeNorm, bound] using htBound5 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [placeNorm, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun htBound e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [hScaleEq11]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left hDiscNeZero

end ArithmeticCore.V.Main7.Main9
