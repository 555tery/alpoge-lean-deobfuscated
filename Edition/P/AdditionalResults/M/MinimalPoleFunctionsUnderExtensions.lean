/- Reading edition
Defines functions regular away from one place, characterizes those with minimal pole
order, and controls their polynomial relations under extensions of curve function fields.
-/

import P.AdditionalResults.P.PlaceRestrictionAndProductFormula
set_option autoImplicit false

namespace SupplementaryConditions.C
open E291425 Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ]
  [Field E] [Algebra k E] [OneVariableFunctionField k E] [Field L] [Algebra k L] [OneVariableFunctionField k L]

def weightedSimplex (O : IndexSet k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.OrderGE a 0
structure InitialLabel (O : IndexSet k Φ) (x : Φ) : Prop where
  reg : weightedSimplex O x
  neg : O.ord2 x < 0
  min : ∀ a, weightedSimplex O a → O.ord2 a < 0 → O.ord2 a ≤ O.ord2 x
variable {O : IndexSet k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem le_base_of_le_direction (v : IndexSet k Φ) {n : ℤ} (hn : n ≤ 0) : v.OrderGE a n ↔ n ≤ v.ord2 a :=
  v.ordGe_iff.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem weightedSimplex.compatible_pairing_sum_formula (h : weightedSimplex O a) : (indexWeight k a : ℤ) = max (-O.ord2 a) 0 := by
  rw [← finsum_neg_part_ord_eq_degree, finsum_eq_single _ O fun v hWitness => max_eq_right (neg_nonpos.2 ((le_base_of_le_direction v le_rfl).1 (h v hWitness)))]
theorem weightedSimplex.const (h : weightedSimplex O a) (h0 : 0 ≤ O.ord2 a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := index_weight_pos_of_transcendental (transcendental_iff_ne_algebra_map.2 (not_exists.1 e))
  have h2 := h.compatible_pairing_sum_formula
  omega
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem weightedSimplex.hSegment (h : weightedSimplex O x) (α β : k) : weightedSimplex O (α • x + algebraMap k Φ β) :=
  fun v hWitness => ((h v hWitness).smul α).add (v.ordGe_zero_algebraMap β)
theorem InitialLabel.ratio_scalar_descends (h : InitialLabel O x) (ha : weightedSimplex O a) (h1 : O.ord2 x ≤ O.ord2 a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.exists_const_order_sub_ge_one (u := a * x⁻¹) (by
    simpa using ((O.ordGe_ord_self a).mono h1).mul (O.ordGe_ord_self x⁻¹))
  have h2 := hα.mul (O.ordGe_ord_self x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, le_base_of_le_direction _ (by have := h.neg; omega)] at h2
  have h3 : weightedSimplex O (a - α • x) := fun v hWitness => (ha v hWitness).sub2 ((h.reg v hWitness).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem InitialLabel.hSegment (h : InitialLabel O x) {α : k} (hα : α ≠ 0) (β : k) :
    InitialLabel O (α • x + algebraMap k Φ β) ∧ O.ord2 (α • x + algebraMap k Φ β) = O.ord2 x := by
  have h1 := (le_base_of_le_direction O h.neg.le).1 (((O.ordGe_ord_self x).smul α).add ((O.ordGe_zero_algebraMap β).mono h.neg.le))
  have h2 : O.ord2 (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((le_base_of_le_direction O le_rfl).2 (not_lt.1 n)).sub2 (O.ordGe_zero_algebraMap β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, le_base_of_le_direction O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.hSegment α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.hSegment α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem exists_minimal_pole_function (h : weightedSimplex O a) (h0 : O.ord2 a < 0) : ∃ x, InitialLabel O x ∧ O.ord2 a ≤ O.ord2 x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, weightedSimplex O x ∧ n < 0 ∧ O.ord2 x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem InitialLabel.alg_closed_points_very_dense (h : InitialLabel O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.ord2 x) (S : Finset (IndexSet k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.OrderGE (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (hWitness : v ∈ S) => v.exists_const_order_sub_ge_one (h.reg v fun e => hS (e ▸ hWitness))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.hSegment one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v hWitness => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 hWitness
    exact (t1 v).2 ((v.ordGe_iff_le_ord h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v hWitness => (t1 v).1 hWitness
  rw [t2, h1.reg.compatible_pairing_sum_formula, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem order_bound_product_linear_coeff (W : IndexSet k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.OrderGE (ρ i) (n i)) :
    ∀ j, W.OrderGE ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.ordGe_zero_one, W.order_ge_zero_left _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine IndexSet.OrderGE.sub2 ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.order_ge_zero_left _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem extension_degree_comp {M : Type} [Field M] [Algebra k M] [OneVariableFunctionField k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    growthRate (ψ.comp φ) = growthRate ψ * growthRate φ := by
  obtain ⟨t, h1, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
  have h2 := degree_ratio_le_height (k := k) ![t, 1] 0 1
  have h3 := index_weight_pos_of_transcendental h1
  have h4 := (ht_map_eq_growth_rate_mul (ψ.comp φ) ![t, 1]).symm.trans (ht_map_eq_growth_rate_mul ψ fun i => φ (![t, 1] i))
  rw [ht_map_eq_growth_rate_mul φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem exists_minpoly_with_pole_bounds (φ : E →ₐ[k] L) {O : IndexSet k L} {x : L} (h : weightedSimplex O x) (h0 : O.ord2 x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ growthRate φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, weightedSimplex (upper_companion φ O) (p.coeff j) ∧ O.ord2 x ≤ (upper_companion φ O).ord2 (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = growthRate φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ extDegree_pos φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : OneVariableFunctionField k M := by
    obtain ⟨t, h1, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
    have := (essFiniteType_and_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finiteDimensional_of_trdeg_le_one ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essFiniteType_and_trdeg_le_one.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have hExtend : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, hRoots⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [hRoots] at e1 e2 hExtend
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => hExtend _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : IndexSet k M) i, W.OrderGE (j ((minpoly E x).coeff i))
      (∑ l, if upper_companion (ψ l) W = O then ramificationBound (ψ l) W * O.ord2 x else 0) := fun W i => by
    have h1 := order_bound_product_linear_coeff W Finset.univ ρ (fun l => if upper_companion (ψ l) W = O then ramificationBound (ψ l) W * O.ord2 x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (ordGe_map_iff _ _ _ _).2 (e ▸ O.ordGe_ord_self x)⟩
      · exact ⟨le_rfl, (ordGe_zero_map_iff _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have hCompanion : ∀ l W, upper_companion (ψ l) W = O → upper_companion j W = upper_companion φ O := fun l W e => by rw [← p2 l, ramification_index_comp, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v hWitness => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := upper_companion_surjective j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => hWitness (hCompanion l W e), ordGe_zero_map_iff] at h1
  have h1 : ∑ W ∈ stableLead j (upper_companion φ O), ∑ l, (if upper_companion (ψ l) W = O then ramificationBound (ψ l) W * O.ord2 x else 0) ≤
      ∑ W ∈ stableLead j (upper_companion φ O), ramificationBound j W * (upper_companion φ O).ord2 ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← mem_jetLead.1 hW, ← order_map]
      refine (le_base_of_le_direction W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ stableLead j (upper_companion φ O), (if upper_companion (ψ l) W = O then ramificationBound (ψ l) W * O.ord2 x else 0) =
      growthRate (ψ l) * O.ord2 x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← sum_step_index_eq_sum_range (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, mem_jetLead]
    exact ⟨fun e => e.2, fun e => ⟨hCompanion l W e, e⟩⟩
  have h3 : ∑ l, growthRate (ψ l) ≤ growthRate j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← extension_degree_comp, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (extDegree_pos φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_step_index_eq_sum_range] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (extDegree_pos j))

theorem exists_power_series_correction (φ : E →ₐ[k] L) {O : IndexSet k L} {x : L} {z : E} (h : InitialLabel O x) (h' : InitialLabel (upper_companion φ O) z) :
    O.ord2 x ≤ (upper_companion φ O).ord2 z ∧ ((upper_companion φ O).ord2 z ≤ O.ord2 x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ growthRate φ ∧
      (m = 1 → growthRate φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, hPoleBound, hLatticeMem, hQuintic, hQuinticImage⟩ := exists_minpoly_with_pole_bounds φ h.reg h.neg.le
  have hValPos := O.transcendental_of_ord_ne_zero h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.ord2 x ≤ (upper_companion φ O).ord2 z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((hQuinticImage i).1.const (by_contra fun e => n ((hQuinticImage i).2.trans (h'.min _ (hQuinticImage i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine hValPos ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at hLatticeMem
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.ratio_scalar_descends (hQuinticImage i).1 (ge.trans (hQuinticImage i).2)
  have hIndep : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (hQuintic (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.hSegment n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at hLatticeMem
    simpa [eval₂_finset_sum, e] using hLatticeMem
  refine ⟨_, α, β, m0, hPoleBound, fun e1 => ?_, rel, hIndep, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.ord2 rel
    obtain ⟨-, a2⟩ := h'.hSegment a0 (β 0)
    have a3 : ∀ w, w.ord2 x = ramificationBound φ w * (upper_companion φ w).ord2 (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← order_map, map_add, map_smul, φ.commutes, ← rel, IndexSet.order_neg3]
    have hEq := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at hEq
    rw [← sum_step_index_eq_sum_range φ (upper_companion φ O), Finset.sum_eq_single_of_mem O (mem_jetLead.2 rfl) fun w hw n => ?_]
    · exact_mod_cast hEq
    have hValEq := (le_base_of_le_direction w le_rfl).1 (h.reg w n)
    rw [a3, mem_jetLead.1 hw, a2] at hValEq
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (ramIndex_pos φ w)) h'.neg) hValEq.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at hLatticeMem
    exact transcendental_iff_ne_algebra_map.1 hValPos c (by simpa [sub_eq_zero] using hLatticeMem)

end
end SupplementaryConditions.C
