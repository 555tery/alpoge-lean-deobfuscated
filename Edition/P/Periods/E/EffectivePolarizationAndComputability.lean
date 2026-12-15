/- Reading edition
Establishes effective matrix and equivariant polarization estimates and proves
computability of the numerical bounds used for projective presentations, certificates, and
counting classes.
-/

import P.Periods.P.PolarizedPeriodMapsAndThetaProducts
import P.Periods.A.AnalyticThetaConjugationAndDescent
import P.AdditionalResults.B.BoundedGenerationOfPolarizedEndomorphisms
import P.Periods.P.PeriodMatrixTraceDualityTransfer
import P.Periods.C.CharpolyPositivityInverses
import P.Periods.P.PolarizedIntertwinersAndArithmeticBounds
import P.Periods.E.EffectiveEquivariantPolarizationBounds
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

namespace Reduction24.Presentation3

open Matrix ExplicitArithmeticBounds

open EndomorphismBounds Module in
theorem generatedBySmallTrace_of_finite2 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → IsPrincipalPolarization j E → FinitelyManyPolarizations (blockDiagonal fun _ : Fin 4 => j) N →
    GeneratedBySmallTrace j E (traceGenerationBound N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.exists_adjoint_star_ring
  let i : endomorphismRing j →ₗ[ℤ] Matrix κ κ ℤ := (endomorphismRing j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (endomorphismRing j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (endomorphismRing j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.hermitian_finiteness_bound h hs).exists_nsmul_mem_closure_of_small_trace (h.is_positive_submultiplicative_trace hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (endomorphismRing j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.detIsUnit, trace_mul_comm]

theorem idempotent_bounded : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → IsPrincipalPolarization j E → GeneratedBySmallTrace j E t → ∀ e ∈ endomorphismRing j, e * e = e →
      HasBoundedSplitting j e (finalCoordinateBound (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he hIdem4
  obtain ⟨F, adjoint, norm⟩ := hE.exists_adjoint_embedding2
  have isPolarizedBound_of_level : F.GeneratedByShort (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (endomorphismRing j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := isPolarizedBound_of_level.exists_adjoint_sum_of_idempotent
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext hIdem4)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (finalCoordinateBound (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem exists_bounded_matrix_square_identity : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (powerTowerBound t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (powerTowerBound t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold powerTowerBound
  obtain ⟨l, hl, hχ, tr⟩ := exists_pos_eigenvalues_of_posDef_mul hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := exists_even_odd_split_of_pos_roots hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have rowSchedule (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    exists_bounded_inverse_mod_charpoly (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [rowSchedule _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (rowSchedule 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem effective_polarized_period_comparison : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → IsPeriodLatticeRetract2 Λ W → IsComplexStructure (periodMatrix W) j →
    GeneratedBySmallTrace j (-J (Fin h) ℤ) t → IsCommensuratePeriodLattice Λ Ω t.factorial →
      HasPolarizedPeriodMaps Ω W (adjustedCurvePointCountBound t).factorial := by
  have norm_dist_estimates := exists_bounded_matrix_square_identity
  unfold adjustedCurvePointCountBound
  generalize powerTowerBound = H at norm_dist_estimates ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, specialize2, hQ, hM⟩ p' span ⟨hOmegaPos, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := exists_principal_complexStructure hOmegaPos
  obtain ⟨j'', p'', hNonzeroLift⟩ := exists_principal_complexStructure hW
  obtain rfl : j' = j'' := p'.real_matrix_eq_of_mul_eq (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [specialize2] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, lA2⟩ :=
    IsComplexStructure.exists_intertwining_matrix p' p (T := N⁻¹ * Q) fun m => mem_periodLattice_iff3.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (mem_periodLattice_iff3.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, hBoundAux2⟩ :=
    IsComplexStructure.exists_intertwining_matrix p p' (T := M * (t.factorial • N)) fun m => mem_periodLattice_iff3.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (mem_periodLattice_iff3.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.exists_bounded_independent_intertwiners hNonzeroLift (IsPrincipalPolarization.hasTraceDuality hNonzeroLift card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') lA2 hBoundAux2
      (IsComplexStructure.mul_cast_injective p (by
      have c : (t.factorial • (1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [map_intCast_mul7, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, specialize2, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := norm_dist_estimates _ _ _ (squaredProductBound t) (card.trans le_add_self) pr.positive
    (pr.posDef_of_trivial_common_kernel hNonzeroLift ha free) (by
      rw [trace_sum, squaredProductBound]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ endomorphismRing j := mem_self_intertwiners_iff_centralizer.1
    (sum_mem fun i _ => mul_mem_integralIntertwiners (pr.mem_of_adjoint_relation hNonzeroLift (ha i)) (ha i))
  have pull := pr.sum_polynomial_pullback_forms hNonzeroLift.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (squaredProductBound t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.exists_period_map_of_intertwiner p' (a := Φ x) (nsmul_mem (mul_mem_integralIntertwiners (ha _)
    (mem_self_intertwiners_iff_centralizer.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem exists_computable_polarization_bound : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (endomorphismRing j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → HasTraceDuality j t.factorial → (∀ s, IsPolarizationForm j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : endomorphismRing j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → endomorphismRing j),
      IsPolarizationForm j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (combinedFactorialProductBound t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold combinedFactorialProductBound
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := exists_scaled_equivariant_lift (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := exists_homogeneous_chart_numerator hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have isPolarizedBound_of_level : F.GeneratedByShort (factorialBound3 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_short_span_of_dual dim AdjointEmbedding.isSeparated2 (by
      positivity) (exists_inner_eq_smul_functional2 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    isPolarizedBound_of_level.exists_adjoint_sum_of_scaled_idem (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := exists_scaled_left_inverse_of_gram_sum hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, polarization_sum_of_scaled_inverse hE (by positivity) key⟩

end

theorem exists_bounded_equivariant_pol : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → HasTraceDuality j t.factorial → IsPolarizationForm j E t.factorial →
      GaloisPreservesPolarizations j ρ χ E →
    (∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ Intertwines2 (ρ s) (ρ s) a a') →
    ∃ E', IsPolarizationForm j E' (levelSixteenFactorialBound t).factorial ∧ ∀ s,
      ScalesPolarization (ρ s) (χ s) E' E' := by
  have h := exists_computable_polarization_bound
  unfold levelSixteenFactorialBound
  generalize combinedFactorialProductBound = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual right_base_of_compatible_forms ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := exists_centralizer_conjugation_action lin
  choose F alt pos conj using conj
  have hF s := similitude_iff_twisted_form_action.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ProfiniteIntegers2) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : endomorphismRing j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := ProfiniteIntegers2.map_intCast_injective (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, hF, hF, twisted_form_action_mul,
      twisted_form_action_mul, ← hF, ← hF,
      ← twisted_form_action_mul_right, ← twisted_form_action_transpose_mul, ← transpose_map, ← map_int_matrix_mul,
        ← map_int_matrix_mul, e])
  let π : ProfiniteIntegers2 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := ProfiniteIntegers2.map_intCast_injective (by
    rw [hF, hF, twisted_form_action_mul, ← similitude_iff_twisted_form_action.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (right_base_of_compatible_forms.quadratic_packing_normal_form (alt 1) (pos 1) (conj 1)).aut_eq_one_of_congruent_mod_sixteen t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.of_dvd3 d)
    (by rintro ⟨s⟩; exact (right_base_of_compatible_forms.quadratic_packing_normal_form (alt s) (pos s) (conj s)).of_dvd3 d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => similitude_iff_twisted_form_action.2 ?_⟩
  change (Int.castRingHom ProfiniteIntegers2).mapMatrix _ = twistedFormAction ρ χ γ
    ((Int.castRingHom ProfiniteIntegers2).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → ProfiniteIntegers2) =
      twistedFormAction ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hF, twisted_form_action_mul_right,
      twisted_form_action_transpose_mul]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (twisted_form_action_mul ρ χ γ s _).symm).trans (term (γ * s)).symm

end Reduction24.Presentation3

section

open ArithBounds ArithBounds.IsArithmeticSubgroup
namespace Reduction24.Presentation3

open NumberField ExplicitArithmeticBounds EndomorphismBounds Height

def projectivePresentationBound (b n S : ℕ) : ℕ := degreeHeightBound2 b n (dimensionAdjustedFactorialBound b S).factorial
  (presentationInputBound b n S (presentationTorsionLevel b (dimensionAdjustedFactorialBound b S).factorial))

structure Bounded2 (b n S : ℕ) : Prop where
  exists_polarization2 : HoldsForBoundedPeriodData b n fun F => ∀ χ, IsCyclotomicCharacter χ →
    ∃ P, IsPolarizationForm F.complex P (dimensionAdjustedFactorialBound b S).factorial ∧ ∀ s,
      ScalesPolarization (F.law s) (χ s) P P
  equations : ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    HasBoundedReduction b n A → HasBoundedEquations (projectivePresentationBound b n S) (logHeight₁ · ≤ projectivePresentationBound b n S) A
  certificateOfLists : ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → HasBoundedReduction b n A →
      ∃ m, ∃ c : ThetaCertificate2 (dimension6 A) (dimensionAdjustedFactorialBound b S).factorial m,
        c.IsValidCertificate3 K n ∧ c.Small2 (presentationCoefficientBound b n S) ∧ c.PresentsVariety2 A
  classes : ∀ g ≤ b, HasEquivalentPair g (min b n) n (combinedEncodingCountBound b n S)

def UniformBoundsOfWeightedTangent : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ b n E, uniformLevelHeightBound e C b ≤ E →
    Bounded2 b n (heightSupportEncodingBound b n E)

end Reduction24.Presentation3

end

section

open ArithBounds ArithBounds.EffectiveBounds
namespace Reduction24.Presentation3

open ExplicitArithmeticBounds EndomorphismBounds

attribute [local irreducible] Computable

attribute [local fun_prop] TorsionTower.computable_discr_exponent_bound degree_discriminant_bound_computable
    computable_coordinate_bound
  computable_scaled_idempotent_bound computable_auxiliary_coordinate_bound computable_required_period_level computable_combinedBound2

@[fun_prop] theorem computable_logNumeratorSupport : Computable boundedListsTotalLength2 :=
  ComputableOperations.computable_list_nat_sum2 (ComputableOperations.computable_list_map2 computable_height_coefficient_lists
    (ComputableOperations.computable_list_length .snd))

@[fun_prop] theorem computable_trace_generation_bound : Computable traceGenerationBound := by
  unfold traceGenerationBound
  fun_prop

@[fun_prop] theorem computable_level_32_degree_bound : Computable levelThirtyTwoDegreeBound := by
  unfold levelThirtyTwoDegreeBound
  fun_prop

@[fun_prop] theorem computable_auxiliary_degree_bound : Computable TorsionTower.extensionDegreeBound := by
  unfold TorsionTower.extensionDegreeBound
  fun_prop

@[fun_prop] theorem computable_sum_of_factorial_bounds : Computable sumOfFactorialBounds := by
  unfold sumOfFactorialBounds
  fun_prop

@[fun_prop] theorem computable_factorialBound : Computable factorialBound3 := by
  unfold factorialBound3
  fun_prop

@[fun_prop] theorem computable_factorial_product_bound : Computable combinedFactorialProductBound := by
  unfold combinedFactorialProductBound
  fun_prop

@[fun_prop] theorem computable_curve_point_count_bound : Computable powerTowerBound := by
  unfold powerTowerBound
  fun_prop

@[fun_prop] theorem computable_cutoff_at : Computable heightBound15 := by
  unfold heightBound15
  fun_prop

@[fun_prop] theorem computable_exponentialCutoffBound : Computable exponentialCutoffBound := by
  unfold exponentialCutoffBound
  fun_prop

@[fun_prop] theorem computable_factorial_exp_parameter : Computable galoisDegreeBound := by
  unfold galoisDegreeBound
  fun_prop

@[fun_prop] theorem computable_factorial_exp_bound : Computable factorialExponentialBound := by
  unfold factorialExponentialBound
  fun_prop

@[fun_prop] theorem computable_support_power_count : Computable supportPowerCountBound := by
  unfold supportPowerCountBound
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_degree_tower_height : Computable fun a => degreeTowerHeightBound (b a) (S a) := by
  unfold degreeTowerHeightBound
  fun_prop

@[fun_prop] theorem computable_torsion_level_factor : Computable fun a => relationDegree2 (b a) (S a) := by
  unfold relationDegree2
  fun_prop

@[fun_prop] theorem computable_presentation_power_bound : Computable fun a => nestedBound3 (b a) (S a) := by
  unfold nestedBound3
  fun_prop

@[fun_prop] theorem computable_presentation_torsion_level : Computable fun a => presentationTorsionLevel (b a) (S a) := by
  unfold presentationTorsionLevel
  fun_prop

@[fun_prop] theorem computable_dim_adjusted_factorial :
    Computable fun a => dimensionAdjustedFactorialBound (b a) (S a) := by
  unfold dimensionAdjustedFactorialBound levelSixteenFactorialBound
  fun_prop

@[fun_prop] theorem computable_discriminant_point_count (hk : Computable k) :
    Computable fun a => discriminantPointCountBound (b a) (S a) (k a) := by
  unfold discriminantPointCountBound adjustedCurvePointCountBound
  fun_prop

@[fun_prop] theorem computable_theta_height_pigeonhole (hk : Computable k) :
    Computable fun a => thetaHeightPigeonholeBound (b a) (S a) (k a) := by
  simp only [thetaHeightPigeonholeBound, ← boundedListsTotalLength2.eq_1]
  fun_prop

@[fun_prop] theorem computable_theta_pigeonhole_sum (hk : Computable k) :
    Computable fun a => thetaPigeonholeSumBound (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [thetaPigeonholeSumBound, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_height_support_encoding : Computable fun a => heightSupportEncodingBound (b a) (n a) (S a) := by
  simp only [heightSupportEncodingBound]
  fun_prop

@[fun_prop] theorem computable_bound5 (hk : Computable k) :
    Computable fun a => degreeHeightBound2 (b a) (n a) (k a) (S a) := by
  unfold degreeHeightBound2
  fun_prop

@[fun_prop] theorem computable_presentation_input_bound (hk : Computable k) :
    Computable fun a => presentationInputBound (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + heightBound15 B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (TorsionTower.discrExponentBound x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => discriminantPointCountBound (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [presentationInputBound] using u.comp (ComputableOperations.computable_nat_add2
    (ComputableOperations.computable_nat_add2 (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_auxiliary_degree_bound.comp (ComputableOperations.computable_nat_add2 hb hk))))) w)

theorem computable_projective_presentation : Computable fun a => projectivePresentationBound (b a) (n a) (S a) := by
  unfold projectivePresentationBound
  fun_prop

theorem computable_presentation_coeff_bound : Computable fun a => presentationCoefficientBound (b a) (n a) (S a) := by
  have k := ComputableOperations.computable_factorial (computable_dim_adjusted_factorial hb hS)
  have l := computable_presentation_torsion_level hb k
  have B := computable_presentation_input_bound hb hS hn l
  have D := ComputableOperations.computable_nat_add2 (ComputableOperations.computable_nat_add2
    (computable_bound5 hb B hn k)
    (ComputableOperations.computable_nat_mul2 (ComputableOperations.computable_nat_mul2 hn B)
      (ComputableOperations.computable_nat_mul2 (.const 2) (ComputableOperations.computable_nat_pow2 l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [presentationCoefficientBound] using
    ComputableOperations.computable_nat_add2 (u.comp (ComputableOperations.computable_nat_pow2 (.const 3)
      (ComputableOperations.computable_nat_mul2 D D))) (ComputableOperations.computable_nat_add2
      (ComputableOperations.computable_nat_add2 k D) D)

theorem computable_combined_encoding_count : Computable fun a => combinedEncodingCountBound (b a) (n a) (S a) := by
  unfold combinedEncodingCountBound
  fun_prop

end Reduction24.Presentation3

end
