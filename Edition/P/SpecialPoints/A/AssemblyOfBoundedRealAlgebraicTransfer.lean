/- Reading edition
Collects closure properties of bounded algebraic numbers and bounded real polynomials, and
combines several structural inputs to derive a transfer statement for bounded rational
interior balls.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.E.EventualSignOfBoundedPolynomialsAtLargePoints
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.RealAlgebraicTransfer
open MvPolynomial Filter SignType

variable {R R' : ℕ} {ι κ : Type}
theorem alg_bound_mono {z : ℝ} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).trans (Nat.cast_le.2 l), k.2.2.2⟩
theorem bounded_neg5 {z : ℝ} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R (-z) := let ⟨P, a, b, c, d⟩ := h
  ⟨P.scaleRoots (-1), Polynomial.scaleRoots_ne_zero a _, (P.natDegree_scaleRoots _).trans_le b, fun i => by
    simpa [abs_mul] using c i, by simpa using Polynomial.scaleRoots_aeval_eq_zero (r := -1) d⟩
theorem bounded_root_of_linear_relation {K : Type} [CommRing K] {z : K} {a b : ℤ} (n : a ≠ 0) (p : |a| ≤ R) (q : |b| ≤ R) (e : a * z + b = 0) : flagWeightsSatisfy R z := by
  have := Int.one_le_abs n
  have d := Polynomial.natDegree_linear (b := b) n
  refine ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, fun t => ?_, by omega, fun i => ?_, ?_⟩
  · rw [t] at d; exact zero_ne_one d
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with u v
    exacts [by omega, by rwa [add_zero], by rwa [zero_add], R.cast_nonneg]
  · rwa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast]
theorem o097893 (algebraic_height_properties : algebraicHeightProperties) {z : ℝ} (h : flagWeightsSatisfy R z) : levelPowerOperator (R + 1) z := by
  obtain ⟨a, b, -⟩ := algebraic_height_properties R z (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩)
  exact ⟨by simpa using a, fun n => by simpa using b (Complex.ofReal_ne_zero.2 n)⟩
theorem le_iff_le_of_sign_sub_eq2 {a b c d : ℝ} (h : sign (a - b) = sign (c - d)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonpos, ← sign_nonpos_iff, h, sign_nonpos_iff, sub_nonpos]
theorem upperRay (algebraic_height_properties : algebraicHeightProperties) : effectiveRealTailBounds := fun R g => by
  have k : ∀ {ι : Type} {P Q : MvPolynomial ι ℝ}, productCoeff R P → productCoeff R Q → (P - Q).totalDegree ≤ R ∧
      ∀ m, levelPowerOperator ((AlgebraicHeight.scale2^[4] R : ℕ) + 1) ((P - Q).coeff m) := fun p q => ⟨(totalDegree_sub _ _).trans (max_le p.1 q.1), fun m => by
    rw [coeff_sub, sub_eq_add_neg]; exact o097893 algebraic_height_properties (AlgebraicHeight.bounded_add4 (p.2 m) (bounded_neg5 (q.2 m)) (le_trans (by norm_num) g))⟩
  have a0 : 2 * (AlgebraicHeight.scale2^[4] R + 1) ^ 2 + 1 ≤ A 1 R := (hSqLe4 _).trans ((ack_mono_right 3 (AlgebraicHeight.ground_iterate_mono_count (le_trans (by norm_num) g))).trans
    ((ack_succ_succ 3 R).ge.trans ((ack_succ_right_le_ack_succ_left 4 R).trans (ack_mono_left R (by norm_num : 5 ≤ 6)))))
  have n : 2 * R + 3 ≤ A 1 R := le_trans (by have := AlgebraicHeight.ground_le_iterated_scale 4 R; nlinarith) a0
  have a : 2 * (((AlgebraicHeight.scale2^[4] R : ℕ) : ℝ) + 1) ^ 2 + 1 ≤ A 1 R := by exact_mod_cast a0
  generalize AlgebraicHeight.scale2^[4] R = B at k a
  have b : 1 ≤ (B : ℝ) + 1 := le_add_of_nonneg_left B.cast_nonneg
  refine ⟨fun S d f u l => ?_, fun S d t c f u l => ?_⟩ <;> obtain ⟨v, s, m⟩ := (f.and_eventually (eventually_ge_atTop u)).exists <;>
    refine d () _ () _ (fun P Q p q => le_iff_le_of_sign_sub_eq2 ?_) s
  · obtain ⟨_, e⟩ := one2 b (k p q).1 (k p q).2
    exact (congrArg _ (map_sub _ P Q).symm).trans (((e v (a.trans (l.le.trans m))).trans (e u (a.trans l)).symm).trans (congrArg _ (map_sub _ P Q)))
  · obtain ⟨_, e⟩ := eq_zero_of_zsmul_eq_zero b (k p q).1 (k p q).2 (a.trans c)
    replace l := (pow_le_pow_right₀ (by nlinarith [one_le_pow₀ (n := 2) b]) n).trans l
    exact (congrArg _ (map_sub _ P Q).symm).trans (((e v (l.trans m)).trans (e u l).symm).trans (congrArg _ (map_sub _ P Q)))
theorem productCoeff_rename2 {f : ι → κ} (i : Function.Injective f) {P : MvPolynomial ι ℝ} (p : productCoeff R P) (l : R ≤ R') (o : 1 ≤ R') : productCoeff R' (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans (p.1.trans l), fun m => (eq_or_ne ((rename f P).coeff m) 0).elim
    (fun e => e ▸ bounded_root_of_linear_relation (b := 0) one_ne_zero (by exact_mod_cast o) (by simp) (by simp)) fun n => by
      obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m n
      rw [coeff_rename_mapDomain f i]; exact alg_bound_mono (p.2 u) l⟩
theorem polynomial_bound_of_small_coeffs {P : MvPolynomial ι ℝ} (t : 2 ≤ R) (d : P.totalDegree ≤ 1) (c : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = 2) : productCoeff R P :=
  ⟨by omega, fun m => by
    rcases c m with e | e | e <;> rw [e]
    exacts [bounded_root_of_linear_relation (b := 0) one_ne_zero (by simp; omega) (by simp) (by simp), bounded_root_of_linear_relation (b := -1) one_ne_zero (by simp; omega) (by simp; omega) (by simp),
      bounded_root_of_linear_relation (b := -2) one_ne_zero (by simp; omega) (by simp; omega) (by simp)]⟩
theorem poly_bound_X (t : 2 ≤ R) (a : ι) : productCoeff R (X a : MvPolynomial ι ℝ) := by
  classical
  exact polynomial_bound_of_small_coeffs t (totalDegree_X a).le fun m => by rw [coeff_X']; split_ifs <;> simp
theorem bounded_X_add_X2 (t : 2 ≤ R) (a b : ι) : productCoeff R (X a + X b : MvPolynomial ι ℝ) := by
  classical
  exact polynomial_bound_of_small_coeffs t ((totalDegree_add _ _).trans (by simp)) fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X', coeff_X']; split_ifs <;> norm_num
theorem snd {α β : Type} [FiniteCoords ℝ α] [FiniteCoords ℝ β] {a a' : α} {b b' : β} (h : Eqv realOrder R' () (a, b) () (a', b')) (l : R ≤ R') (o : 1 ≤ R') :
    Eqv realOrder R () b () b' := fun P Q p q => by
  have e : ∀ (a : α) (b : β) P, ev (K := ℝ) (a, b) (rename Sum.inr P) = ev b P := fun a b P => eval_rename _ _ P
  simpa only [e] using h _ _ (productCoeff_rename2 Sum.inr_injective p l o) (productCoeff_rename2 Sum.inr_injective q l o)
theorem ratio_scalar_descends {α : Type} [FiniteCoords ℝ α] {a a' : α} (h : Eqv realOrder R () a () a') (t : 2 ≤ R) (i j k) :
    FiniteCoords.e (K := ℝ) a i ≤ FiniteCoords.e (K := ℝ) a j + FiniteCoords.e (K := ℝ) a k ↔ FiniteCoords.e (K := ℝ) a' i ≤ FiniteCoords.e (K := ℝ) a' j + FiniteCoords.e (K := ℝ) a' k := by
  simpa [ev, realOrder] using h _ _ (poly_bound_X t i) (bounded_X_add_X2 t j k)
theorem eqv_coord_relation {α : Type} [FiniteCoords ℝ α] {a a' : α} (h : Eqv realOrder R () a () a') (t : 2 ≤ R) (i) :
    FiniteCoords.e (K := ℝ) a i ≤ 0 ↔ FiniteCoords.e (K := ℝ) a' i ≤ 0 := by
  simpa [ev, realOrder] using h _ _ (poly_bound_X t i) (polynomial_bound_of_small_coeffs t (by simp) (P := 0) (by simp))
theorem le_ack_iterate2 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem exists_finite_valuation_conditions (adjugateTracePairing : realEquivalenceExtension) (output : realFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) (algebraic_height_properties : algebraicHeightProperties) : boundedRationalInteriorBall := fun σ _ R S g c d ⟨x, m⟩ => by
  have g' : 65536 ≤ R := g
  let T : (σ → ℝ) × ℝ → Prop := fun p => ¬ p.2 ≤ 0 ∧ ∀ y, (∀ i, y i ≤ p.1 i + p.2 ∧ p.1 i ≤ y i + p.2) → S y
  have c1 : lexKey ℝ (σ → ℝ) ≤ R + 1 := show Fintype.card (σ × Unit) ≤ _ by simp; omega
  have c2 : lexKey ℝ ((σ → ℝ) × ℝ) ≤ R + 1 := show Fintype.card (σ × Unit ⊕ Unit) ≤ _ by simp; omega
  have l1 := le_ack_iterate2 1 (R + 1)
  have hInterior := le_ack_iterate2 2 (A 1 (R + 1))
  obtain ⟨r, hrPos, r1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 m)
  obtain ⟨⟨x, r⟩, ⟨t1, t2⟩, hPoint⟩ := (output Unit ((σ → ℝ) × ℝ) (A 1 (R + 1)) (le_trans (by omega) l1) (Nat.zero_le _) (c2.trans l1)
    (fun _ p => T p.2) (fun _ p _ p' e t => by
      have e := snd (a := p.1) (a' := p'.1) e le_rfl (by omega)
      refine ⟨(eqv_coord_relation e (by omega) (.inr ())).not.1 t.1, fun y' h => ?_⟩
      obtain ⟨y, k⟩ := adjugateTracePairing _ (σ → ℝ) (R + 1) (le_trans g' R.le_succ) c2 c1 () p'.2 () p.2 (fun P Q p q => (e P Q p q).symm) y'
      exact d () y () y' (fun P Q p q => (snd k R.le_succ (by omega) P Q p q).symm) (t.2 y fun i =>
        ⟨(ratio_scalar_descends k (by omega) (.inr (i, ())) (.inl (.inl (i, ()))) (.inl (.inr ()))).1 (h i).1,
          (ratio_scalar_descends k (by omega) (.inl (.inl (i, ()))) (.inr (i, ())) (.inl (.inr ()))).1 (h i).2⟩))
    () () (x, r) ⟨hrPos.not_ge, fun y h => r1 ((dist_pi_le_iff hrPos.le).2 fun i => abs_sub_le_iff.2
      ⟨sub_le_iff_le_add'.2 (h i).1, sub_le_iff_le_add'.2 (h i).2⟩)⟩).1
  have s : hasBoundedCoords ℝ (A 4 (R + 1)) (x, r) := mem_roots_map_of_eval_eq_zero.2.1 Unit _ (A 2 (A 1 (R + 1))) (le_trans (by omega) hInterior) (Nat.zero_le _)
    (c2.trans (l1.trans hInterior)) () _ (fun j => j.elim) hPoint
  have a : 2 * (A 4 (R + 1) + 1) ^ 2 + 1 ≤ A 5 R := ack_iterate_bound R
  have hxAbsLe : ∀ i, |x i| ≤ (A 4 (R + 1) + 1 : ℕ) := fun i => (o097893 algebraic_height_properties (s (.inl (i, ())))).1.trans_eq (Nat.cast_succ _).symm
  have sr : 1 ≤ (A 4 (R + 1) + 1 : ℕ) * r := by
    have : 1 ≤ _ * |r| := (o097893 algebraic_height_properties (s (.inr ()))).2 (not_le.1 t1).ne'
    rwa [← Nat.cast_succ, abs_of_pos (not_le.1 t1)] at this
  have b : 0 < A 4 (R + 1) + 1 := Nat.succ_pos _
  generalize A 4 (R + 1) + 1 = B, A 5 R = C at a hxAbsLe sr b
  have b' : (1 : ℝ) ≤ B := by exact_mod_cast b
  have a' : 2 * (B : ℝ) ^ 2 + 1 ≤ C := by exact_mod_cast a
  refine ⟨fun i => round (B * x i) / B, fun i => bounded_root_of_linear_relation (a := B) (b := -round (B * x i)) (by omega) (by rw [Nat.abs_cast]; nlinarith) ?_
    (by push_cast; rw [mul_div_cancel₀ _ (by positivity), add_neg_cancel]), fun y h => t2 y fun i => ?_⟩
  · have := abs_sub_abs_le_abs_sub (round (B * x i) : ℝ) (B * x i)
    rw [abs_sub_comm, abs_mul, Nat.abs_cast] at this
    rw [abs_neg, ← Int.cast_le (R := ℝ)]
    push_cast
    nlinarith [abs_sub_round (B * x i), hxAbsLe i]
  · have h1 := abs_le.1 ((dist_le_pi_dist y _ i).trans h)
    have h2 := abs_le.1 (abs_sub_round (B * x i))
    have h3 : B * (1 / (C : ℝ)) ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by nlinarith)]; nlinarith
    have h4 : B * ((round (B * x i) / B : ℚ) : ℝ) = round (B * x i) := by push_cast; exact mul_div_cancel₀ _ (by positivity)
    exact ⟨le_of_mul_le_mul_left (by nlinarith) (one_pos.trans_le b'), le_of_mul_le_mul_left (by nlinarith) (one_pos.trans_le b')⟩

end PureShimuraBounds2.K.RealAlgebraicTransfer
