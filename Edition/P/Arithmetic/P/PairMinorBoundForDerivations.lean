/- Reading edition
Develops quotients of bounded integer polynomials, specialisation maps and derivation
identities for quotient relations, then derives pair minor height bounds from quotient
minor bounds.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section
namespace ArithmeticCore.PointBounds2.ExplicitPairHeightBound
open StatementData NumberField Height MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V.importedCharts
open Fintype (card)

private lemma bounded_mono146 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_X_one {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private lemma bounded_rename36 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded2 g P) : Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma quotOfSize_mono6 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : QuotOfSize2 e w x) : QuotOfSize2 e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, bounded_mono146 h hp, bounded_mono146 h hq, h0, he⟩

private lemma quot_of_size_inv {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : QuotOfSize2 e w x) (h0 : x ≠ 0) : QuotOfSize2 e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, hQNonneg2, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero hQNonneg2 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma quotOfSize_inv_aeval {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : Bounded2 e c) (h0 : aeval w c ≠ 0) :
    QuotOfSize2 e w (aeval w c)⁻¹ :=
  ⟨1, c, bounded_one e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma quotOfSize_coordinate (P : Pair) (b : Fin (P.M + 1)) : QuotOfSize2 1 P.x (P.x b) :=
  ⟨X b, 1, bounded_X_one b, bounded_one 1, by simp, by simp⟩

private lemma val_eq_phi_of_mem19 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private lemma val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem19 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem19 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_mul32 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem19 z (mul_mem hx hy), val_eq_phi_of_mem19 z hx, val_eq_phi_of_mem19 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_sub15 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_eq_phi_of_mem19 z (sub_mem hx hy), val_eq_phi_of_mem19 z hx, val_eq_phi_of_mem19 z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_ne_zero_and_val_inv3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := val_mul32 z hy hi
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma val_sum8 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : RationalPoint2 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_eq_phi_of_mem19 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_eq_phi_of_mem19 z (hf i)).symm

private lemma aeval_mem_and_val_eq4 {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set wSub : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval wSub P : K) = aeval w P := comp_aeval_apply wSub z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval wSub P) = aeval (fun l ↦ z.φ (wSub l)) P :=
    comp_aeval_apply wSub z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval wSub P).2, ?_⟩
  rw [← h1, val_eq_phi_of_mem19 z (aeval wSub P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_eq_phi_of_mem19 z (hw l)).symm))

private lemma val_det_eq_det_map {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : RationalPoint2 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set matSub : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (matSub.det : K) = M.det :=
    (RingHom.map_det z.A.subtype matSub).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_eq_phi_of_mem19 z matSub.det.2]
  refine (RingHom.map_det z.φ matSub).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_eq_phi_of_mem19 z (hM i j)).symm)

private lemma val_ne_zero_of_inv_mem {P : Pair} {e : ℕ} {F : Type} [Field F] {z : RationalPoint2 P.K F}
    (hz : containsBoundedQuotients e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : QuotOfSize2 e P.x y⁻¹) : z.val y ≠ 0 :=
  (val_ne_zero_and_val_inv3 z hy (hz _ hi) h0).1

private lemma derivation_aeval_eq_sum_pderiv21 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma derivation_of_quotient_relation {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_aeval_eq_sum_pderiv21, derivation_aeval_eq_sum_pderiv21] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma log_height_coord_le_log_height {P : Pair} {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_one2]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma pow_four_le_and_le_of_forward {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, hGBound⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold baseGrowth
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have hIdLeG : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (hGBound b)⟩
  exact Function.monotone_iterate_of_id_le hIdLeG (show 1 ≤ 9 by norm_num) b

end ArithmeticCore.PointBounds2.ExplicitPairHeightBound

namespace ArithmeticCore.PointBounds2
open StatementData NumberField Height MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V.importedCharts
open ArithmeticCore.PointBounds2.ExplicitPairHeightBound
open Fintype (card)

theorem pair_minor_bound_holds : PairMinorBoundStatement := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu hIndexJ F _ _ z hz
  obtain ⟨hR, hDImp⟩ := hC g P T hP
  obtain ⟨hDerivative, hDerivBound⟩ := hDImp hD
  have hPowFourLe := pow_four_le_and_le_of_forward hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [hPowFourLe.1, hPowFourLe.2]
  have hgLe : g ≤ G' g := by nlinarith
  have hGLower6 : 1 ≤ G' g := by nlinarith
  have hGLe18 : G g ≤ G' g := hPowFourLe.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hMemA4 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → QuotOfSize2 e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (quotOfSize_mono6 he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hMemA4 hGLower6 (quotOfSize_coordinate P b)
  have hxg : ∀ l, QuotOfSize2 g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, bounded_one g, bounded_one g, by simp, by simp⟩
    · exact quotOfSize_mono6 h0 (quotOfSize_coordinate P l)
  have hShiftX : ∀ s l, P.shiftDerivation s (P.x l) ∈ z.A := fun s l ↦ hMemA4 hGLe18 (hDerivative (P.x l) s (hxg l))
  have huMem : ∀ β i, u β i ∈ z.A := fun β i ↦ hMemA4 hgLe (hu β i)
  have hShiftMem : ∀ s β i, P.shiftDerivation s (u β i) ∈ z.A := fun s β i ↦ hMemA4 hGLe18 (hDerivative _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ hIndexJ β (by
    rw [Pair.logJacobian2]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have huInvMem : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ hMemA4 hgLe (quot_of_size_inv (hu β i) (hu0 β i))
  have hValNeZero : ∀ β, z.val (P.logJacobian2 (u β)) ≠ 0 := fun β ↦
    val_ne_zero_of_inv_mem hz (hMemA4 hGLe18 (hDerivBound (u β) (hu β))) (hIndexJ β)
      (quotOfSize_mono6 hGLe18 (quot_of_size_inv (hDerivBound (u β) (hu β)) (hIndexJ β)))
  have hEvalMem : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (aeval_mem_and_val_eq4 z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have hYMem : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have hShiftYMem : ∀ s l, P.shiftDerivation s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact hShiftX _ _
    | inr b => exact hShiftX _ _
  have hEvalYMem : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (aeval_mem_and_val_eq4 z Y hYMem F).2.symm
  have hEvalYMemA : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (aeval_mem_and_val_eq4 z Y hYMem F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have hYComp : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb hSizePos2 hRAux using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have hRhoZero : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, hYComp]
    exact hSizePos2 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have hPderivEq : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have hPderivNeZero : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← hPderivEq]; exact hRAux b
    rw [hPderivEq]
    refine val_ne_zero_of_inv_mem hz (hEvalMem _) hPderivNeZero (quotOfSize_mono6 h2g (quotOfSize_inv_aeval P.x ?_ hPderivNeZero))
    exact bounded_rename36 _ (bounded_pderiv none (hRb b))
  choose num den hnum hden hDenAux hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have hpEval : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hqEval : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have hRhoBound : ∀ b, Bounded2 (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine bounded_mono146 ?_ (bounded_rename36 _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, Bounded2 (2 * (g + 1) ^ 4) (p k) ∧ Bounded2 (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨bounded_mono146 hgg (bounded_rename36 _ (hnum k.1 k.2)),
      bounded_mono146 hgg (bounded_rename36 _ (hden k.1 k.2))⟩
  have hQNonneg2 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    val_ne_zero_of_inv_mem hz (hEvalMem _) (hDenAux k.1 k.2)
      (quotOfSize_mono6 hgLe (quotOfSize_inv_aeval P.x (hden k.1 k.2) (hDenAux k.1 k.2)))
  have htan : IsTangentData ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.shiftDerivation s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [hEvalYMem, hRhoZero, val_zero2]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), hEvalYMem, aeval_rename, hYComp]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun hVarMem ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hVarMem)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.shiftDerivation s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [val_one2]
      · simp [h, Ne.symm h, val_zero2]
    · have hch := derivation_aeval_eq_sum_pderiv21 (P.shiftDerivation s) Y (ρ i)
      rw [hRhoZero, map_zero] at hch
      rw [← val_zero2 z, hch, val_sum8 z _ fun l ↦ mul_mem (hEvalYMemA _) (hShiftYMem s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [val_mul32 z (hEvalYMemA _) (hShiftYMem s l), hEvalYMem]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [hEvalYMem, hEvalYMem, hqEval, hpEval]
    refine ⟨hQNonneg2 k, ?_⟩
    rw [← val_mul32 z (hEvalMem _) (huMem _ _), hnd]
  have hShiftEq : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.shiftDerivation s (u k.1 k.2)) =
      ∑ l, z.val (P.shiftDerivation s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := derivation_of_quotient_relation (P.shiftDerivation s) Y (p k) (q k) (u k.1 k.2)
      (by rw [hqEval, hpEval]; exact hnd k.1 k.2)
    simp only [hEvalYMem]
    rw [← val_mul32 z (hEvalYMemA _) (hShiftMem _ _ _), key,
      val_sum8 z _ fun l ↦ mul_mem (hShiftYMem s l) (sub_mem (hEvalYMemA _) (mul_mem (hEvalYMemA _) (huMem _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [val_mul32 z (hShiftYMem s l) (sub_mem (hEvalYMemA _) (mul_mem (hEvalYMemA _) (huMem _ _))),
      val_sub15 z (hEvalYMemA _) (mul_mem (hEvalYMemA _) (huMem _ _)), val_mul32 z (hEvalYMemA _) (huMem _ _)]
  have hValFamily : ∀ β, tangentLogMinor (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.shiftDerivation s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.logJacobian2 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.shiftDerivation s (u β t)) / z.val (u β t)).det = _
    rw [Pair.logJacobian2, val_det_eq_det_map z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, val_mul32 z (hShiftMem s β t) (huInvMem β t),
        (val_ne_zero_and_val_inv3 z (huMem β t) (huInvMem β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hShiftMem j β i) (huInvMem β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard hRhoBound hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.shiftDerivation s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.shiftDerivation s (u k.1 k.2))) htan hquot hShiftEq with hex | hBounds2
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := hBounds2 (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [hValFamily]; exact hValNeZero _)
      (fun w ↦ by rw [hValFamily]; exact hValNeZero _)
    have hPropVal : placeLogSum (tangentLogMinor (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.shiftDerivation s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        placeLogSum (fun β ↦ z.val (P.logJacobian2 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [placeLogSum, hValFamily]
    rw [← hPropVal]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with hHDef
    have hHNonneg : 0 ≤ H := logHeight_nonneg _
    have hLogHeightLe5 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact log_height_coord_le_log_height z _
      | inr b => exact log_height_coord_le_log_height z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ hLogHeightLe5 l
        _ = _ := by simp [Fintype.card_sum]
    have hDimBound : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have hDimBoundReal : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hDimBound
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left hDimBoundReal hHNonneg]

end ArithmeticCore.PointBounds2
