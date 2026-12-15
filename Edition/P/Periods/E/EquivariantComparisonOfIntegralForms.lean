/- Reading edition
Establishes scaled trace duality on a fixed subring and uses integral form comparison to
obtain an equivariant unit with a computably bounded pullback.
-/

import P.AdditionalResults.L.LatticeComparisonAndDimensionInvariance
import P.Periods.P.PolarizationActionsAndCongruenceRigidity

section

open ArithBounds.EffectiveBounds
namespace Reduction24

open Matrix ExplicitArithmeticBounds RealInnerProductSpace

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j U U' V : Matrix κ κ ℝ} {E E' a b : Matrix κ κ ℤ}
    {k : ℕ}

private abbrev realCast : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix

private theorem transpose_mul_realCast_mul (ha : a ∈ endomorphismRing j) (E : Matrix κ κ ℤ) :
    jᵀ * realCast (aᵀ * E) = (realCast a)ᵀ * (jᵀ * realCast E) := by
  rw [map_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul,
    show j * realCast a = realCast a * j from (intertwines_self_iff_mem.2 ha).symm,
    transpose_mul]
  rfl

private theorem exists_mul_eq_smul (h : IsPolarizationForm j E k) (X : Matrix κ κ ℤ) :
    ∃ b, E * b = k • X := by
  obtain ⟨D, hD⟩ := h.exponent
  refine ⟨-Dᵀ * X, ?_⟩
  rw [← mul_assoc, mul_neg, ← neg_mul, ← h.alternating, ← transpose_mul, hD, transpose_smul,
    transpose_one,
    smul_mul_assoc, one_mul]

open scoped MatrixOrder in
private theorem exists_unit_factorization3 (h : IsPolarizationForm j E k) : ∃ U, IsUnit U ∧ jᵀ * realCast E = Uᵀ * U :=
  CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive

private theorem mul_realCast_eq_smul_transpose (hU : jᵀ * realCast E = Uᵀ * U) (hU' : jᵀ * realCast E' = U'ᵀ * U')
    (hV : U * V = 1)
    (ha : a ∈ endomorphismRing j) (hb : E * b = k • (aᵀ * E')) :
      U * realCast b = k • ((U' * realCast a * V)ᵀ * U') := by
  have e := congrArg (fun X => Vᵀ * (jᵀ * realCast X)) hb
  simp only [map_nsmul, mul_smul_comm, transpose_mul_realCast_mul ha, hU'] at e
  rw [map_mul, ← mul_assoc jᵀ, hU, ← mul_assoc, ← mul_assoc, ← transpose_mul, hV, transpose_one,
    one_mul] at e
  simp only [e, transpose_mul, mul_assoc]

omit [DecidableEq κ] in
private theorem gram_difference_posSemidef_of_trace_le {c : ℝ} (h : (V * Vᵀ).trace ≤ c) (U : Matrix κ κ ℝ) :
    (c • (Uᵀ * U) - (V * U)ᵀ * (V * U)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (by simp [IsHermitian, mul_assoc]) fun z => ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec,
    ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec z, vecMul_transpose, vecMul_transpose, ← mulVec_mulVec,
      sub_nonneg]
  generalize U *ᵥ z = y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ =>
    mul_self_nonneg (y i)))
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec,
    Finset.sum_mul Finset.univ (fun i => ∑ _l, _),
    ← sq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem form_difference_posSemidef_of_trace_le (hU : jᵀ * realCast E = Uᵀ * U)
    (hU' : jᵀ * realCast E' = U'ᵀ * U') (hV : U * V = 1)
    (k₀ : k ≠ 0) (ha : a ∈ endomorphismRing j) {c t : ℕ} (ht : Fintype.card κ ≤ t)
    (h : (k • (U' * realCast a * V) * (k • (U' * realCast a * V))ᵀ).trace ≤
      c * (k • (U * realCast 1 * V) * (k • (U * realCast 1 * V))ᵀ).trace) :
    (jᵀ * ((c * t) • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef := by
  rw [show ∀ X : Matrix κ κ ℤ, X.map ((↑) : ℤ → ℝ) = realCast X from fun _ => rfl]
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  rw [map_one, mul_one, hV] at h
  generalize hW : U' * realCast a * V = W at h
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, transpose_one, mul_one,
    trace_one] at h
  simp only [nsmul_eq_mul, mul_le_mul_iff_right₀ k₁] at h
  have e : W * U = U' * realCast a := by rw [← hW, mul_assoc, mul_eq_one_comm.1 hV, mul_one]
  have key := gram_difference_posSemidef_of_trace_le (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ht) c.cast_nonneg))
    U
  rw [e, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul, transpose_mul, ← mul_assoc, mul_assoc _ U'ᵀ] at key
  rwa [map_sub, map_nsmul, mul_sub, mul_smul_comm, hU, map_mul, ← mul_assoc, transpose_mul_realCast_mul ha, hU']

private theorem integral_embedding_with_scaled_dual {R : Subring (Matrix κ κ ℤ)} (le : R ≤ endomorphismRing j)
    (h : IsPolarizationForm j E k)
    (h' : IsPolarizationForm j E' k) (k₀ : k ≠ 0) (hU : jᵀ * realCast E = Uᵀ * U)
      (hU' : jᵀ * realCast E' = U'ᵀ * U')
    (unit : IsUnit U') (hV : U * V = 1) (closed : ∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R)
    (dual : ∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = k * φ a)
    {e : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ)} (inner : ∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace)
    {ι : R →+ EuclideanSpace ℝ (κ × κ)} (hι : ∀ a, ι a = e (k • (U' * realCast a * V))) :
    IntegralEmbeddingWithScaledDual ι (k ^ 4) := by
  have value (x y : R) (b) (hb : E * b = k • (y.1ᵀ * E')) :
    ⟪ι x, ι y⟫ = (k * (x.1 * b).trace : ℤ) := by
    rw [hι, hι, inner, smul_mul_assoc, trace_smul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc,
      mul_assoc,
      transpose_smul, smul_mul_assoc, ← mul_realCast_eq_smul_transpose hU hU' hV (le y.2) hb, ← mul_assoc V,
        mul_eq_one_comm.1 hV, one_mul,
      ← map_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact congrArg _ (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨(injective_iff_map_eq_zero ι).2 fun a ha => ?_, fun x y => ?_, fun φ => ?_⟩
  · rw [hι, e.map_eq_zero_iff, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_zero_iff_right (Nat.cast_ne_zero.2 k₀),
      (IsUnit.of_mul_eq_one_right U hV).mul_left_eq_zero, unit.mul_right_eq_zero] at ha
    exact Subtype.ext (map_injective Int.cast_injective (ha.trans (map_zero realCast).symm))
  · exact (exists_mul_eq_smul h _).elim fun b hb => ⟨_, value x y b hb⟩
  obtain ⟨b, hb⟩ := dual φ
  obtain ⟨y, hy⟩ := exists_mul_eq_smul h' (b.1ᵀ * E)
  refine ⟨⟨y, closed _ (nsmul_mem b.2 k) y (by rw [hy, transpose_smul, smul_mul_assoc])⟩, fun x =>
    ?_⟩
  rw [value x _ (k • k • b.1) (by
    have t := congrArg transpose hy
    rw [transpose_mul, transpose_smul, transpose_mul, transpose_transpose, h.alternating,
      h'.alternating, mul_neg,
      neg_mul, smul_neg, neg_inj] at t
    rw [t, mul_smul_comm, mul_smul_comm]), mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, hb]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end

private theorem eq_left_mul_of_scaled_generators {R : Type} [Ring R] [Module.IsTorsionFree ℤ R] {u : R ≃+ R}
    {k n r : ℕ} (h : k * n ≠ 0)
    {x : Fin r → R} (span : ∀ m, ∃ c : Fin r → ℤ, n • m = ∑ i, c i • x i) (one : ∀ i,
      u (k • x i) = u 1 * k • x i)
    (m : R) : u m = u 1 * m := by
  obtain ⟨c, hc⟩ := span m
  refine smul_right_injective R (r := ((k * n : ℕ) : ℤ)) (Nat.cast_ne_zero.2 h) ?_
  simp only [natCast_zsmul, ← map_nsmul, ← mul_smul_comm, mul_smul, hc, Finset.smul_sum,
    smul_comm k (c _), map_sum,
    map_zsmul, one, Finset.mul_sum]

private theorem computable_form_comparison_input : Computable intertwinerBound :=
  have s : Computable fun t : ℕ => t * t := BasicComputability.computable_nat_mul4 .id .id
  have f : Computable fun t : ℕ => t.factorial ^ 4 :=
    BasicComputability.computable_nat_pow4 (BasicComputability.computable_factorial2 .id) (.const 4)
  have c : Computable fun t : ℕ => approximationBound (t * t) := computable_coordinate_bound.comp s
  BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_add4 s s)
    (BasicComputability.computable_nat_add4 f (BasicComputability.computable_nat_mul4 f c))

theorem computable_form_comparison_bound : Computable formComparisonBound2 :=
  have h : Computable fun t => latticeComparisonBound (intertwinerBound t) :=
    computable_lattice_comparison_bound.comp computable_form_comparison_input
  BasicComputability.computable_nat_mul4 h .id

theorem exists_unit_with_bounded_pullback : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (R : Subring (Matrix κ κ ℤ)) (E E' : Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t → R ≤ endomorphismRing j →
    IsPolarizationForm j E t.factorial → IsPolarizationForm j E' t.factorial →
    (∀ a ∈ R, ∀ b, E * b = aᵀ * E → b ∈ R) → (∀ a ∈ R, ∀ b, E' * b = aᵀ * E → b ∈ R) →
    (∀ φ : R →+ ℤ, ∃ b : R, ∀ a : R, (a * b : Matrix κ κ ℤ).trace = t.factorial * φ a) →
    ∃ u ∈ R, IsUnit u ∧ (jᵀ * (formComparisonBound2 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ _ _ j R E E' t hκ le h h' closed closed' dual
  unfold formComparisonBound2
  have k₀ := t.factorial_ne_zero
  generalize hk : t.factorial = k at *
  obtain ⟨e, inner, norm⟩ := exists_matrix_frobenius_isometry2 κ
  obtain ⟨U, unit, hU⟩ := exists_unit_factorization3 h
  obtain ⟨U', unit', hU'⟩ := exists_unit_factorization3 h'
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 unit
  let ρ (X : Matrix κ κ ℝ) : R →+ Matrix κ κ ℝ :=
    .mk' (fun a => k • (X * realCast a * V)) fun a b => by
    rw [Subring.coe_add, map_add, mul_add, add_mul, smul_add]
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix κ κ ℝ → R →+ EuclideanSpace ℝ (κ × κ), ∀ X a,
    ι X a = e (k • (X * realCast a * V)) :=
    ⟨fun X => e.toAddEquiv.toAddMonoidHom.comp (ρ X), fun _ _ => rfl⟩
  have emb := integral_embedding_with_scaled_dual le h h k₀ hU hU unit hV closed dual inner (hι U)
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (κ × κ)) ≤ t * t := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    gcongr
  obtain ⟨r, hr, x, basis, n, n₀, span⟩ := emb.exists_short_spanning_family (pow_ne_zero 4 k₀) dim
  choose y hy using fun i => exists_mul_eq_smul h ((x i).1ᵀ * E)
  let w : Fin r ⊕ Fin r → R := Sum.elim (fun i => k • x i) fun i =>
    ⟨y i, closed _ (nsmul_mem (x i).2 k) _ (by rw [hy, transpose_smul, smul_mul_assoc])⟩
  have left (i) : U * realCast (w (.inl i)) * V = k • (U * realCast (x i) * V) := by
    rw [show (w (.inl i)).1 = k • (x i).1 from rfl, map_nsmul, mul_smul_comm, smul_mul_assoc]
  have right (i) : U * realCast (w (.inr i)) * V = (U * realCast (w (.inl i)) * V)ᵀ := by
    rw [left, show (w (.inr i)).1 = y i from rfl, mul_realCast_eq_smul_transpose hU hU hV (le (x i).2) (hy i),
      smul_mul_assoc, mul_assoc, hV,
      mul_one, transpose_smul]
  have star (a) : U * realCast (w a.swap) * V = (U * realCast (w a) * V)ᵀ := by
    rcases a with i | i
    exacts [right i, by rw [right, transpose_transpose]; rfl]
  have small (a) : ‖e (U * realCast (w a) * V)‖ ≤ intertwinerBound t := by
    have s (i) : ‖e (U * realCast (w (.inl i)) * V)‖ ≤ intertwinerBound t := by
      rw [left, ← hι]
      exact (basis.short i).trans (Nat.cast_le.2 (hk ▸ le_add_left le_add_self))
    rcases a with i | i
    · exact s i
    · refine le_of_eq_of_le ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (s i)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner, inner, right,
        transpose_transpose,
        trace_mul_comm]
  have act (X a) (m : R) :
    ι X (m * w a) = e.conj (LinearMap.mulRight ℝ (U * realCast (w a) * V)) (ι X m) := by
    simp only [hι, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply,
      Subring.coe_mul, map_mul,
      smul_mul_assoc, mul_assoc]
    rw [← mul_assoc V U, hV', one_mul]
  have : Module.Finite ℤ R :=
    .of_injective R.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  have : Module.IsTorsionFree ℤ R :=
    Function.Injective.moduleIsTorsionFree R.subtype Subtype.val_injective fun _ _ =>
      map_zsmul R.subtype _ _
  obtain ⟨u, comm, bound⟩ :=
    exists_equivariant_aut_norm_sq_le R _ _ (fun a => AddMonoidHom.mulRight (w a)) _ Sum.swap (ι U) (ι U') _
    (intertwinerBound t)
    (dim.trans (le_add_right le_self_add)) (by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact le_add_right (add_le_add hr hr)) (pow_ne_zero 4 k₀) (hk ▸ le_add_left le_self_add) emb
    (integral_embedding_with_scaled_dual le h h' k₀ hU hU' unit' hV closed' dual inner (hι U')) (act U) (act U')
    (fun a p q => by
      obtain ⟨p, rfl⟩ := e.surjective p
      obtain ⟨q, rfl⟩ := e.surjective q
      simp only [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, inner,
        star]
      rw [transpose_mul q, transpose_transpose, mul_assoc p])
    fun a p => by
      obtain ⟨p, rfl⟩ := e.surjective p
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulRight_apply, mul_comm]
      exact (norm _ _).trans (mul_le_mul_of_nonneg_left (small a) (norm_nonneg _))
  have mul := eq_left_mul_of_scaled_generators (u := u) (mul_ne_zero k₀ n₀) span
    fun i => (congrArg u (one_mul _)).symm.trans (comm (.inl i) 1)
  generalize latticeComparisonBound (intertwinerBound t) = c at bound
  refine ⟨u 1, (u 1).2,
    .of_mul_eq_one (u.symm 1).1 (congrArg Subtype.val ((mul _).symm.trans (u.apply_symm_apply 1))),
      ?_⟩
  have key := bound 1
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hι, hι, inner, inner] at key
  exact form_difference_posSemidef_of_trace_le hU hU' hV k₀ (le (u 1).2) hκ key

end Reduction24

end

namespace Reduction24

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def fixedEndomorphismSubring (α : G →* RingAut (endomorphismRing j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (endomorphismRing j).subtype

private theorem mem_fixedEndomorphismSubring_iff {α : G →* RingAut (endomorphismRing j)} {a : Matrix κ κ ℤ} :
    a ∈ fixedEndomorphismSubring α ↔ ∃ h : a ∈ endomorphismRing j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [fixedEndomorphismSubring, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem scaled_trace_dual_of_fixed_subring [Fintype G] (α : G →* RingAut (endomorphismRing j)) {d : ℕ}
    (dual : HasTraceDuality j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
      (φ : fixedEndomorphismSubring α →+ ℤ) :
    ∃ b : fixedEndomorphismSubring α, ∀ a : fixedEndomorphismSubring α,
      (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : endomorphismRing j) : ((∑ s, α s a : endomorphismRing j) : Matrix κ κ ℤ) ∈ fixedEndomorphismSubring α :=
    mem_fixedEndomorphismSubring_iff.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : endomorphismRing j →+ fixedEndomorphismSubring α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := mem_fixedEndomorphismSubring_iff.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) :
    ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one,
      map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : endomorphismRing j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

theorem computable_equivariant_form_bound : Computable equivariantFormComparisonBound :=
  computable_form_comparison_bound.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem exists_equivariant_unit_bounded_form : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E E' : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → HasTraceDuality j t.factorial → IsPolarizationForm j E t.factorial →
      IsPolarizationForm j E' t.factorial →
    (∀ s, ScalesPolarization (ρ s) (χ s) E E) → (∀ s, ScalesPolarization (ρ s) (χ s) E' E') →
    (∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ Intertwines2 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ IntertwinesComplex j j u ∧ (∀ s, Intertwines2 (ρ s) (ρ s) u u) ∧
      (jᵀ * (equivariantFormComparisonBound t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual right_base_of_compatible_forms admissible_eval conj conj' lin
  obtain ⟨α, hα⟩ := exists_centralizer_conjugation_action lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ProfiniteIntegers2.int_dvd_of_coe_dvd (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ProfiniteIntegers2) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, ScalesPolarization (ρ s) (χ s) F F) (s) (a b : endomorphismRing j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E :=
        ProfiniteIntegers2.map_intCast_injective (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, similitude_iff_twisted_form_action.1 (hF s),
      similitude_iff_twisted_form_action.1 (conj s), ← twisted_form_action_mul_right, ← twisted_form_action_transpose_mul, ← transpose_map,
      ← map_int_matrix_mul, ← map_int_matrix_mul, e])
  let π : ProfiniteIntegers2 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    right_base_of_compatible_forms.aut_eq_one_of_congruent_mod_sixteen t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t :=
    (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t)
    (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (hPolarization2 : IsPolarizationForm j F t.factorial) (hF : ∀ s,
    ScalesPolarization (ρ s) (χ s) F F) :
      ∀ a ∈ fixedEndomorphismSubring β, ∀ b, F * b = aᵀ * E → b ∈ fixedEndomorphismSubring β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := mem_fixedEndomorphismSubring_iff.1 ha
    refine mem_fixedEndomorphismSubring_iff.2 ⟨hPolarization2.mem_of_adjoint_relation right_base_of_compatible_forms ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, hPolarization2.mem_of_adjoint_relation right_base_of_compatible_forms ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := hPolarization2.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y =>
      nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := exists_unit_with_bounded_pullback κ j (fixedEndomorphismSubring β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (mem_fixedEndomorphismSubring_iff.1 ha).1)
    (right_base_of_compatible_forms.of_dvd3 d) (admissible_eval.of_dvd3 d) (closed right_base_of_compatible_forms conj) (closed admissible_eval conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (scaled_trace_dual_of_fixed_subring β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a =>
        (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := mem_fixedEndomorphismSubring_iff.1 hu
  refine ⟨u, unit, intertwines_self_iff_mem.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [Intertwines2]
  conv_rhs => rw [show u.map ((↑) : ℤ → ProfiniteIntegers2) = _ from this, mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, mul_one]

end Reduction24
