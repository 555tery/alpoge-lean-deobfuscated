/- Reading edition
Studies logarithmic derivative vectors of field elements relative to valuation subrings,
proving Leibniz rules, algebraic closure stability, span valuation bounds, and existence
of unit-valued tuples controlling logarithmic Jacobian determinants.
-/

import Mathlib
set_option autoImplicit false

namespace DerivationHeights.Val
open Polynomial IntermediateField Filter Submodule Function
noncomputable section
variable {k L ι : Type} [Field k] [Field L] [Algebra k L] (D : ι → Derivation k L L) {O : ValuationSubring L}
  {N : Submodule O (ι → L)} {a c x : L}
def coordWeight (c : L) : ι → L := fun i => D i c
def generatorPencil (c : L) : ι → L := fun i => D i c / c
variable {D}
theorem smul_mem_of_mem_valuationSubring (h : x ∈ O) {w : ι → L} (m : w ∈ N) : x • w ∈ N := N.smul_mem ⟨x, h⟩ m
theorem scaleChain (m : generatorPencil D a ∈ N) (h : x * a ∈ O) : x • coordWeight D a ∈ N := by
  convert smul_mem_of_mem_valuationSubring h m using 1
  ext i
  by_cases z : a = 0 <;> simp [coordWeight, generatorPencil, z, mul_assoc, mul_div_cancel₀]
theorem generatorPencil_eq_inv_smul : generatorPencil D a = a⁻¹ • coordWeight D a := funext fun _ => div_eq_inv_mul _ _
theorem generatorPencil_mul (h : a ≠ 0) (h' : c ≠ 0) : generatorPencil D (a * c) = generatorPencil D a + generatorPencil D c := funext fun i => by
  simp only [generatorPencil, Derivation.leibniz, smul_eq_mul, Pi.add_apply]
  field_simp
  ring
theorem logDeriv_zpow2 (h : a ≠ 0) (m : ℤ) : generatorPencil D (a ^ m) = m • generatorPencil D a := funext fun i => by
  simp only [generatorPencil, Derivation.leibniz_zpow, smul_eq_mul, Pi.smul_apply, zsmul_eq_mul, zpow_sub_one₀ h]
  field_simp
theorem gradient_polynomial_eval (P : L[X]) (e : L) : coordWeight D (P.eval e) = P.sum (fun i a => e ^ i • coordWeight D a) + P.derivative.eval e • coordWeight D e := by
  ext j
  rw [derivative_eval, eval_eq_sum]
  simp only [coordWeight, Polynomial.sum, map_sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_root_of_pow_eq [IsAlgClosed L] [CharZero L] (q : ∀ m : ℕ, (m : L)⁻¹ ∈ O) {P : L[X]} {e : L} (h : ∀ i, generatorPencil D (P.coeff i) ∈ N)
    (r : P.eval e = 0) (s : P.derivative.eval e ≠ 0) (t : ∀ ρ ∈ P.derivative.roots, e / (e - ρ) ∈ O) : generatorPencil D e ∈ N := by
  by_cases e0 : e = 0
  · exact (show generatorPencil D e = 0 from funext fun _ => by simp [generatorPencil, e0]) ▸ zero_mem N
  obtain ⟨β, hβ⟩ : ∃ β, β = P.derivative.eval e := ⟨_, rfl⟩
  have k1_2 : C β⁻¹ * P.derivative.comp (C e * X) ∈ lifts O.subtype := by
    have f := (IsAlgClosed.splits P.derivative).eq_prod_roots
    have l : ∀ S : Multiset L, (∀ ρ ∈ S, e - ρ ≠ 0 ∧ e / (e - ρ) ∈ O) → C ((S.map fun ρ => X - C ρ).prod.eval e)⁻¹ *
        (S.map fun ρ => X - C ρ).prod.comp (C e * X) ∈ lifts O.subtype := fun S => by
      induction S using Multiset.induction_on with
      | empty => exact fun _ => by simp
      | cons ρ S i =>
        intro u
        obtain ⟨u0, u1⟩ := u ρ (S.mem_cons_self ρ)
        rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, mul_comp, mul_inv, C_mul, mul_mul_mul_comm]
        refine mul_mem ⟨1 + C ⟨_, u1⟩ * (X - 1), Polynomial.funext fun z => ?_⟩ (i fun ρ m => u ρ (Multiset.mem_cons_of_mem m))
        simp
        field_simp
        ring
    have := l _ fun ρ m => ⟨fun z => s (sub_eq_zero.1 z ▸ isRoot_of_mem_roots m), t ρ m⟩
    have relativeMass := leadingCoeff_ne_zero.2 (show P.derivative ≠ 0 from fun z => s (by rw [z, eval_zero]))
    rw [hβ]
    generalize P.derivative.roots = S, P.derivative.leadingCoeff = l at f this relativeMass
    rwa [f, eval_mul, mul_comp, eval_C, C_comp, mul_inv, C_mul, mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ relativeMass, C_1, one_mul]
  have hShiftedCoeffMem : ∀ i, (β * e)⁻¹ * e ^ (i + 1) * P.coeff (i + 1) ∈ O := fun i => by
    obtain ⟨z, hz⟩ := (lifts_iff_coeff_lifts _).1 k1_2 i
    convert mul_mem z.2 (q (i + 1)) using 1
    rw [show (z : L) = _ from hz, coeff_C_mul, comp_C_mul_X_coeff, coeff_derivative]
    push_cast
    field_simp
    ring
  have hCoeffMem40 : ∀ i, (β * e)⁻¹ * e ^ i * P.coeff i ∈ O := fun i => by
    refine i.casesOn ?_ hShiftedCoeffMem
    rw [eval_eq_sum_range, Finset.sum_range_succ'] at r
    rw [mul_assoc, mul_comm (e ^ _), show P.coeff .zero * e ^ Nat.zero = _ from eq_neg_of_add_eq_zero_right r, mul_neg, Finset.mul_sum]
    exact neg_mem (sum_mem fun i _ => by convert hShiftedCoeffMem i using 1; ring)
  have hFirstTerm := congrArg ((β * e)⁻¹ • ·) (gradient_polynomial_eval (D := D) P e)
  simp only [r, show coordWeight D 0 = 0 from funext fun i => map_zero (D i), smul_zero, smul_add, ← hβ, smul_smul, Polynomial.sum,
    Finset.smul_sum] at hFirstTerm
  rw [generatorPencil_eq_inv_smul, show e⁻¹ = (β * e)⁻¹ * β by rw [← hβ] at s; field_simp, eq_neg_of_add_eq_zero_right hFirstTerm.symm]
  exact neg_mem (sum_mem fun i _ => scaleChain (h i) (hCoeffMem40 i))

theorem exists_ratio_mem_valuationSubring (O : ValuationSubring L) (c : L) (S : Finset L) (h : S.Nonempty) : ∃ ρ ∈ S, ∀ ρ' ∈ S, (c - ρ) / (c - ρ') ∈ O := by
  obtain ⟨ρ, m, l⟩ := S.exists_min_image (fun ρ => O.valuation (c - ρ)) h
  exact ⟨ρ, m, fun ρ' m' => (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (l ρ' m') zero_le))⟩

theorem pairModel_property [IsAlgClosed L] [CharZero L] (q : ∀ m : ℕ, (m : L)⁻¹ ∈ O) {K : Type} [Field K] [Algebra K L]
    (h : ∀ a : K, generatorPencil D (algebraMap K L a) ∈ N) (hc : IsAlgebraic K c) : generatorPencil D c ∈ N := by
  have := (algebraMap K L).charZero
  induction hn : (minpoly K c).natDegree using Nat.strong_induction_on generalizing c with | _ n ih => ?_
  classical
  have s := (minpoly.irreducible hc.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K c)
  have d0 : (minpoly K c).derivative ≠ 0 := fun z => s (by rw [z, map_zero])
  obtain ⟨ρ, m, l⟩ := exists_ratio_mem_valuationSubring O c (insert 0 ((minpoly K c).derivative.aroots L).toFinset) (Finset.insert_nonempty _ _)
  have k1_2 : ∀ a ∈ K⟮ρ⟯, generatorPencil D a ∈ N := fun a b => by
    rcases Finset.mem_insert.1 m with rfl | m
    · obtain ⟨a, rfl⟩ := adjoin_zero.le b
      exact h a
    have r := (mem_aroots.1 (Multiset.mem_toFinset.1 m)).2
    have i := IsAlgebraic.isIntegral ⟨_, d0, r⟩
    have := adjoin.finiteDimensional i
    refine ih _ ?_ (isAlgebraic_iff.1 (.of_finite K (⟨a, b⟩ : K⟮ρ⟯))) rfl
    rw [← hn, ← minpoly_eq (⟨a, b⟩ : K⟮ρ⟯)]
    exact (((minpoly.natDegree_le _).trans_eq (adjoin.finrank i)).trans (natDegree_le_of_dvd (minpoly.dvd K ρ r) d0)).trans_lt
      (natDegree_derivative_lt (minpoly.natDegree_pos hc.isIntegral).ne')
  have ev : ∀ (Q : K[X]) z, ((Q.map (algebraMap K L)).comp (X + C ρ)).eval z = aeval (z + ρ) Q := fun Q z => by simp [eval_comp]
  have de : (((minpoly K c).map (algebraMap K L)).comp (X + C ρ)).derivative =
    ((minpoly K c).derivative.map (algebraMap K L)).comp (X + C ρ) := by simp [derivative_comp]
  have hShiftedCoeffMem := exists_root_of_pow_eq (D := D) (N := N) q (P := ((minpoly K c).map (algebraMap K L)).comp (X + C ρ)) (e := c - ρ) (fun i => k1_2 _ (by
      rw [show ((minpoly K c).map (algebraMap K L)).comp (X + C ρ) = (((minpoly K c).map (algebraMap K K⟮ρ⟯)).comp
        (X + C (AdjoinSimple.gen K ρ))).map (algebraMap K⟮ρ⟯ L) by
          rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_add, map_X, map_C]; rfl, coeff_map]
      exact Subtype.prop _)) (by rw [ev, sub_add_cancel, minpoly.aeval]) (by rwa [de, ev, sub_add_cancel]) fun t u => by
    rw [sub_sub, add_comm]
    exact l _ (Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨d0, (ev _ _).symm.trans (de ▸ isRoot_of_mem_roots u)⟩)))
  have hCoeffMem40 := l 0 (Finset.mem_insert_self _ _)
  rw [sub_zero, div_eq_inv_mul] at hCoeffMem40
  rw [generatorPencil_eq_inv_smul, show coordWeight D c = coordWeight D (c - ρ) + coordWeight D ρ from funext fun i => by simp [coordWeight], smul_add]
  refine add_mem (scaleChain hShiftedCoeffMem hCoeffMem40) (scaleChain (k1_2 ρ (mem_adjoin_simple_self K ρ)) ?_)
  rw [show c⁻¹ * ρ = c / c - c⁻¹ * (c - ρ) by ring]
  exact sub_mem ((O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_self_le_one _))) hCoeffMem40

theorem linear_form_val_le_of_mem_span {T : Set (ι → L)} (φ : (ι → L) →ₗ[L] L) {w} (m : w ∈ span O T) :
    φ w = 0 ∨ ∃ t ∈ T, O.valuation (φ w) ≤ O.valuation (φ t) := by
  induction m using span_induction with
  | mem t m => exact .inr ⟨t, m, le_rfl⟩
  | zero => exact .inl (map_zero φ)
  | add a b _ _ p q =>
    rw [map_add]
    rcases p with p | ⟨t, m, p⟩
    · rwa [p, zero_add]
    rcases q with q | ⟨t', m', q⟩
    · exact .inr ⟨t, m, by rwa [q, add_zero]⟩
    exact .inr ((O.valuation.map_add' _ _).elim (fun l => ⟨t, m, l.trans p⟩) fun l => ⟨t', m', l.trans q⟩)
  | smul c a _ p =>
    rw [show φ (c • a) = c * φ a from φ.map_smul (c : L) a]
    exact p.imp (fun z => by rw [z, mul_zero]) fun ⟨t, m, l⟩ => ⟨t, m, (map_mul _ _ _).trans_le
      ((mul_le_of_le_one_left' (O.valuation_le_one c)).trans l)⟩
theorem hermitianDomain2 [Fintype ι] [DecidableEq ι] {α : Type} {T : Set α} (f : α → ι → L) (w : ι → ι → L) (m : ∀ i, w i ∈ span O (f '' T))
    (z : (Matrix.of w).det ≠ 0) : ∃ t : ι → α, (∀ i, t i ∈ T) ∧ O.valuation (Matrix.of w).det ≤ O.valuation (Matrix.of (f ∘ t)).det := by
  have : ∀ s : Finset ι, ∃ w' : ι → ι → L, (∀ i, w' i ∈ span O (f '' T) ∧ (i ∈ s → w' i ∈ f '' T)) ∧
      O.valuation (Matrix.of w).det ≤ O.valuation (Matrix.of w').det := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨w, fun i => ⟨m i, fun h => by cases h⟩, le_rfl⟩
    | insert j s _ ih =>
      obtain ⟨w', p, l⟩ := ih
      have := linear_form_val_le_of_mem_span (Matrix.detRowAlternating.toMultilinearMap.toLinearMap w' j) (p j).1
      simp only [MultilinearMap.toLinearMap_apply, update_eq_self] at this
      obtain ⟨t, q, l'⟩ := this.resolve_left fun e => z (O.valuation.zero_iff.1 (le_zero_iff.1 (l.trans_eq (O.valuation.zero_iff.2 e))))
      refine ⟨update w' j t, fun i => ?_, l.trans l'⟩
      by_cases e : i = j
      · rw [e, update_self]
        exact ⟨subset_span q, fun _ => q⟩
      · rw [update_of_ne e]
        exact ⟨(p i).1, fun h => (p i).2 ((Finset.mem_insert.1 h).resolve_left e)⟩
  obtain ⟨w', p, l⟩ := this .univ
  choose t q e using fun i => (p i).2 (Finset.mem_univ i)
  exact ⟨t, q, l.trans_eq (by rw [← funext e]; rfl)⟩
theorem hCompact2 {α : Type} (G : α → ValuationSubring L → Prop) (h : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → ∃ (u : α) (T : Set L), T.Finite ∧ T ⊆ (O : ValuationSubring L) ∧
    ∀ O' : ValuationSubring L, T ⊆ O' → G u O') : ∃ U : Finset α, ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → ∃ u ∈ U, G u O := by
  by_contra! H
  choose V p q using H
  obtain ⟨𝒢, g⟩ := Ultrafilter.exists_le (atTop : Filter (Finset α))
  obtain ⟨u, T, f, s, r⟩ := h
    { carrier := {x | ∀ᶠ U in (𝒢 : Filter (Finset α)), x ∈ V U}
      mul_mem' := fun a b => a.mp (b.mono fun _ b a => mul_mem a b)
      one_mem' := .of_forall fun _ => one_mem _
      add_mem' := fun a b => a.mp (b.mono fun _ b a => add_mem a b)
      zero_mem' := .of_forall fun _ => zero_mem _
      neg_mem' := fun a => a.mono fun _ => neg_mem
      mem_or_inv_mem' := fun x => Ultrafilter.eventually_or.1 (.of_forall fun U => (V U).mem_or_inv_mem x) }
    fun c => .of_forall fun U => p U c
  obtain ⟨U, a, b⟩ := (((eventually_all_finite f).2 s).and (g (eventually_ge_atTop {u}))).exists
  exact q U u (Finset.singleton_subset_iff.1 b) (r _ a)
end
noncomputable section
open Finset
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
scoped notation "𝐯" => ValuationSubring.valuation
def Top (O : ValuationSubring L) (a : L) : Prop := a ≠ 0 ∧ 𝐯 O a < 1 ∧ ∀ y ≠ 0, ∃ m : ℕ, 𝐯 O a ^ m ≤ 𝐯 O y
theorem valuation_pos (h : a ≠ 0) : 0 < 𝐯 O a := zero_lt_iff.2 ((𝐯 O).ne_zero_iff.2 h)
theorem valuation_le_of_comap_le (O : ValuationSubring L) (z : h ≠ 0) : 𝐯 O a ≤ 𝐯 O h ↔ a / h ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (valuation_pos z)]
variable (D) in
abbrev hLabel (u : Fin n → L) : L := (Matrix.of (generatorPencil D ∘ u)).det
theorem Top.top_of_pow_valuation_le {x : L} (t : Top O x) (a0 : a ≠ 0) {m : ℕ} (l : 𝐯 O a ^ m ≤ 𝐯 O x) : Top O a :=
  ⟨a0, not_le.1 fun q => (l.trans_lt t.2.1).not_ge (one_le_pow₀ q), fun y hyPos => (t.2.2 y hyPos).elim fun j q =>
    ⟨m * j, (pow_mul _ _ _).trans_le ((pow_le_pow_left' l j).trans q)⟩⟩
theorem exists_top {y : Fin n → L} (tb : IsTranscendenceBasis k y) (o : ∀ c, algebraMap k L c ∈ O) (ne : O ≠ ⊤) : ∃ a, Top O a := by
  by_contra! H
  obtain ⟨x₀, -, h0⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  have hxPolar : ∀ a : {a // a ≠ 0 ∧ 𝐯 O a < 1}, ∃ b : {a // a ≠ 0 ∧ 𝐯 O a < 1}, ∀ m : ℕ, 𝐯 O b.1 < 𝐯 O a.1 ^ m := fun a => by
    have := H a
    simp only [Top, a.2.1, a.2.2, ne_eq, not_false_eq_true, true_and, not_forall, not_exists, not_le] at this
    obtain ⟨b, base_specialization, q⟩ := this
    exact ⟨⟨b, base_specialization, (q 0).trans_eq (pow_zero _)⟩, q⟩
  choose f hf using hxPolar
  obtain ⟨x, p, q⟩ : ∃ x : ℕ → L, (∀ i, x i ≠ 0 ∧ 𝐯 O (x i) < 1) ∧ ∀ i m, 𝐯 O (x (i + 1)) < 𝐯 O (x i) ^ m :=
    ⟨fun i => (f^[i] ⟨x₀⁻¹, inv_ne_zero fun z => h0 (z ▸ zero_mem O), (map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀
      (not_le.1 (mt (O.valuation_le_one_iff _).1 h0)))⟩).1, fun i => (f^[i] _).2, fun i m => by
        simp only [iterate_succ_apply']; exact hf _ m⟩
  have k1_2 : ∀ j (β : ℕ → ℕ), 𝐯 O (x j) < ∏ i ∈ range j, 𝐯 O (x i) ^ β i := fun j β => by
    induction j with
    | zero => exact (p 0).2
    | succ j ih => exact (q j (1 + β j)).trans_le (by rw [prod_range_succ, pow_add, pow_one]; exact mul_le_mul_left ih.le _)
  have hShiftedCoeffMem : ∀ j (α β : ℕ → ℕ), ∏ i ∈ range (j + 1), 𝐯 O (x i) ^ α i = ∏ i ∈ range (j + 1), 𝐯 O (x i) ^ β i → α j ≤ β j :=
    fun j α β e => not_lt.1 fun l => by
      rw [prod_range_succ, prod_range_succ] at e
      exact (mul_lt_mul_of_pos_right (k1_2 j β) (pow_pos (valuation_pos (p j).1) (β j))).not_ge (e.ge.trans ((mul_le_of_le_one_left'
        (prod_le_one fun i _ => pow_le_one' (p i).2.le _)).trans ((pow_le_pow_right_of_le_one' (p j).2.le l).trans_eq (pow_succ' _ _))))
  have hCoeffMem40 : ∀ j (α β : ℕ → ℕ), ∏ i ∈ range j, 𝐯 O (x i) ^ α i = ∏ i ∈ range j, 𝐯 O (x i) ^ β i → ∀ i < j, α i = β i := fun j α β => by
    induction j with
    | zero => exact fun _ _ h => by cases h
    | succ j ih =>
      intro e i l
      have := (hShiftedCoeffMem j α β e).antisymm (hShiftedCoeffMem j β α e.symm)
      rw [prod_range_succ, prod_range_succ, this] at e
      exact (Nat.lt_succ_iff_lt_or_eq.1 l).elim (ih (mul_right_cancel₀ (pow_pos (valuation_pos (p j).1) _).ne' e) i) fun z => z ▸ this
  have hActive : AlgebraicIndependent k x := algebraicIndependent_iff.2 fun P e => by_contra fun P0 => by
    obtain ⟨j, hj⟩ := P.vars.exists_nat_subset_range
    have s : ∀ α ∈ P.support, α.support ⊆ range j := fun α m i u => hj ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨α, m, u⟩)
    have w : ∀ α ∈ P.support, 𝐯 O (algebraMap k L (P.coeff α) * ∏ i ∈ α.support, x i ^ α i) = ∏ i ∈ range j, 𝐯 O (x i) ^ α i :=
      fun α m => by
        rw [map_mul, ((O.valuation_le_one_iff _).2 (o _)).antisymm ((inv_le_one₀ (valuation_pos ((_root_.map_ne_zero _).2
          (MvPolynomial.mem_support_iff.1 m)))).1 (by rw [← map_inv₀, ← map_inv₀]; exact (O.valuation_le_one_iff _).2 (o _))), one_mul,
          prod_subset (s α m) fun i _ u => by rw [Finsupp.notMem_support_iff.1 u, pow_zero]]
        simp only [map_prod, map_pow]
    obtain ⟨α, m, l⟩ := P.support.exists_max_image (fun α => ∏ i ∈ range j, 𝐯 O (x i) ^ α i) (MvPolynomial.support_nonempty.2 P0)
    have z : 𝐯 O _ ≠ 0 := (w α m).trans_ne (prod_ne_zero_iff.2 fun i _ => (pow_pos (valuation_pos (p i).1) _).ne')
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← add_sum_erase _ _ m] at e
    refine z (((𝐯 O).map_add_eq_of_lt_left ((𝐯 O).map_sum_lt z fun β u => ?_)).symm.trans ((𝐯 O).zero_iff.2 e))
    obtain ⟨u, u'⟩ := mem_erase.1 u
    rw [w α m, w β u']
    exact (l β u').lt_of_ne fun e => u (Finsupp.ext fun i => (lt_or_ge i j).elim (hCoeffMem40 j β α e i) fun c => by
      rw [Finsupp.notMem_support_iff.1 fun d => c.not_gt (mem_range.1 (s α m d)),
        Finsupp.notMem_support_iff.1 fun d => c.not_gt (mem_range.1 (s β u' d))])
  exact (Cardinal.lt_aleph0_of_finite (Fin n)).not_ge (Cardinal.mk_nat.ge.trans (hActive.cardinalMk_le_trdeg.trans_eq tb.cardinalMk_eq_trdeg.symm))
theorem Top.exists_coarsening_top (t : Top O a) : ∃ O₁, O ≤ O₁ ∧ O₁ ≠ ⊤ ∧ ∀ b ≠ 0, 𝐯 O₁ b < 1 → Top O b := by
  have l : ∀ y ∈ O, ∀ m : ℕ, 𝐯 O a * 𝐯 O y ^ m ≤ 1 := fun y h m => mul_le_one' t.2.1.le (pow_le_one' ((O.valuation_le_one_iff _).2 h) m)
  have normExponent : ∀ {y z : O.ValueGroup} m, y ≤ z → 𝐯 O a * z ^ m ≤ 1 → 𝐯 O a * y ^ m ≤ 1 := fun m h =>
    (mul_le_mul_right (pow_le_pow_left' h m) _).trans
  let S : Subring L :=
    { carrier := {y | ∀ m : ℕ, 𝐯 O a * 𝐯 O y ^ m ≤ 1}
      mul_mem' := fun {y z} p q m => by
        rw [map_mul]
        rcases le_total (𝐯 O y) (𝐯 O z) with h | h
        · exact normExponent m (mul_le_mul_left h _) (by rw [← sq, ← pow_mul]; exact q _)
        · exact normExponent m (mul_le_mul_right h _) (by rw [← sq, ← pow_mul]; exact p _)
      one_mem' := l 1 (one_mem O)
      add_mem' := fun p q m => ((𝐯 O).map_add' _ _).elim (fun h => normExponent m h (p m)) fun h => normExponent m h (q m)
      zero_mem' := l 0 (zero_mem O)
      neg_mem' := fun p m => by rw [(𝐯 O).map_neg]; exact p m }
  refine ⟨O.ofLE S l, l, fun e => ?_, fun b base_specialization h => ?_⟩
  · have : 𝐯 O a * 𝐯 O a⁻¹ ^ 2 ≤ 1 := e.ge (ValuationSubring.mem_top a⁻¹) 2
    rw [sq, map_inv₀, mul_inv_cancel_left₀ (valuation_pos t.1).ne', inv_le_one₀ (valuation_pos t.1)] at this
    exact t.2.1.not_ge this
  obtain ⟨m, q⟩ := not_forall.1 (show ¬ ∀ m : ℕ, 𝐯 O a * 𝐯 O b⁻¹ ^ m ≤ 1 from fun q => h.not_ge ((inv_le_one₀ (valuation_pos base_specialization)).1
    ((map_inv₀ _ _).ge.trans ((ValuationSubring.valuation_le_one_iff (O.ofLE S l) _).2 q))))
  rw [map_inv₀, inv_pow, mul_inv_le_iff₀ (pow_pos (valuation_pos base_specialization) m), one_mul] at q
  exact t.top_of_pow_valuation_le base_specialization (not_le.1 q).le
theorem Top.exists_power_normalization (t : Top O a) (h0 : h ≠ 0) : ∃ m : ℤ, h / a ^ m ∈ O ∧ a / (h / a ^ m) ∈ O := by
  have p := valuation_pos (O := O) t.1
  obtain ⟨M, q⟩ := t.2.2 h h0
  obtain ⟨M', q'⟩ := t.2.2 _ (inv_ne_zero h0)
  obtain ⟨m, u, v⟩ := Int.exists_greatest_of_bdd (P := fun m => 𝐯 O h ≤ 𝐯 O a ^ m) ⟨M, fun z l =>
    (zpow_le_zpow_iff_right_of_lt_one₀ p t.2.1).1 ((zpow_natCast _ _).trans_le (q.trans l))⟩
    ⟨-M', by rwa [zpow_neg, zpow_natCast, le_inv_comm₀ (valuation_pos h0) (pow_pos p _), ← map_inv₀]⟩
  refine ⟨m, (valuation_le_of_comap_le O (zpow_ne_zero m t.1)).1 (u.trans_eq (map_zpow₀ _ _ _).symm), ?_⟩
  rw [div_div_eq_mul_div, ← zpow_one_add₀ t.1, ← valuation_le_of_comap_le O h0, map_zpow₀]
  exact (not_le.1 fun l => by have := v _ l; omega).le
variable {E : IntermediateField k L}
theorem Top.split (t : Top O a) (m : a ∈ E) (H : Finset L) (hH : ∀ h ∈ H, h ∈ E ∧ h ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → L),
    (∀ j, e j ∈ E ∧ e j ≠ 0 ∧ e j ∈ O) ∧ ∏ j, e j = a ∧ ∀ h ∈ H, generatorPencil D h ∈ span O ((generatorPencil D ∘ e) '' Set.univ) := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => a, fun _ => ⟨m, t.1, (O.valuation_le_one_iff _).1 t.2.1.le⟩, by simp, by simp⟩
  | insert h H _ ih =>
    obtain ⟨ι, _, e, p, q, r⟩ := ih fun h m => hH h (mem_insert_of_mem m)
    obtain ⟨hE, h0⟩ := hH h (mem_insert_self _ _)
    obtain ⟨j, -, l⟩ := univ.exists_min_image (fun j => 𝐯 O (e j)) (nonempty_iff_ne_empty.2 fun z => t.2.1.ne (by
      rw [← q, z, prod_empty, map_one]))
    obtain ⟨μ, u, v⟩ := (t.top_of_pow_valuation_le (p j).2.1 (by rw [← q, map_prod]; exact pow_card_le_prod _ _ _ l)).exists_power_normalization h0
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / e j ^ μ := ⟨_, rfl⟩
    have hRhoMem3 : ρ ∈ E := hρ ▸ div_mem hE (zpow_mem (p j).1 μ)
    have z0 := zpow_ne_zero μ (p j).2.1
    have hRhoPositive : ρ ≠ 0 := hρ ▸ div_ne_zero h0 z0
    rw [← hρ] at u v
    have g : ∀ o : Option ι, generatorPencil D (o.elim ρ (update e j (e j / ρ))) ∈ span O ((generatorPencil D ∘ fun o : Option ι =>
      o.elim ρ (update e j (e j / ρ))) '' Set.univ) := fun o => subset_span ⟨o, trivial, rfl⟩
    refine ⟨Option ι, inferInstance, fun o => o.elim ρ (update e j (e j / ρ)), Option.forall.2 ⟨⟨hRhoMem3, hRhoPositive, u⟩,
      (forall_update_iff e fun _ x => x ∈ E ∧ x ≠ 0 ∧ x ∈ O).2 ⟨⟨div_mem (p j).1 hRhoMem3, div_ne_zero (p j).2.1 hRhoPositive, v⟩, fun i _ => p i⟩⟩, ?_, ?_⟩
    · simp only [Fintype.prod_option, Option.elim]
      rw [prod_update_of_mem (mem_univ j), ← mul_assoc, mul_div_cancel₀ _ hRhoPositive, ← q, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j)]
    generalize span O (_ '' (Set.univ : Set (Option ι)) : Set (Fin n → L)) = N at g ⊢
    have g' : ∀ i, generatorPencil D (e i) ∈ N := fun i => by
      have := g (some i)
      by_cases c : i = j
      · rw [c, Option.elim, update_self] at this
        rw [c, ← mul_div_cancel₀ (e j) hRhoPositive, generatorPencil_mul hRhoPositive (div_ne_zero (p j).2.1 hRhoPositive)]
        exact add_mem (g none) this
      · rwa [Option.elim, update_of_ne c] at this
    refine forall_mem_insert _ _ _ |>.2 ⟨?_, fun h m => span_le.2 (Set.image_subset_iff.2 fun i _ => g' i) (r h m)⟩
    rw [← mul_div_cancel₀ h z0, ← hρ, generatorPencil_mul z0 hRhoPositive, logDeriv_zpow2 (p j).2.1]
    exact add_mem (zsmul_mem (g' j) μ) (g none)
theorem ne_zero_of_logJacobian_ne_zero2 {u : Fin n → L} (z : hLabel D u ≠ 0) (i : Fin n) : u i ≠ 0 := fun e =>
  z (Matrix.det_eq_zero_of_row_eq_zero i fun a => by simp [generatorPencil, e])
theorem exists_unit_tuple_of_gradient_det {e : Fin n → L} (p : ∀ i, e i ∈ E ∧ e i ∈ O) (z : (Matrix.of fun i => coordWeight D (e i)).det ≠ 0) :
    ∃ u : Fin n → L, (∀ i, u i ∈ E ∧ 𝐯 O (u i) = 1) ∧ 𝐯 O (Matrix.of fun i => coordWeight D (e i)).det ≤ 𝐯 O (hLabel D u) := by
  refine hermitianDomain2 (T := {u | u ∈ E ∧ 𝐯 O u = 1}) (generatorPencil D) _ (fun i => ?_) z
  have k : ∀ u ∈ E, 𝐯 O u = 1 → coordWeight D u ∈ span O (generatorPencil D '' {u | u ∈ E ∧ 𝐯 O u = 1}) := fun u a b => one_smul L (coordWeight D u) ▸
    scaleChain (subset_span ⟨u, ⟨a, b⟩, rfl⟩) ((O.valuation_le_one_iff _).1 (by rw [one_mul, b]))
  refine ((O.valuation_le_one_iff _).2 (p i).2).eq_or_lt.elim (k _ (p _).1) fun c => ?_
  convert k _ (add_mem (one_mem E) (p _).1) ((𝐯 O).map_one_add_of_lt c) using 1
  exact funext fun a => by simp [coordWeight]
theorem Top.exists_unit_logJacobian_ge (t : Top O a) (m : a ∈ E) {h : Fin n → L} (hE : ∀ i, h i ∈ E) (z : hLabel D h ≠ 0) :
    ∃ u : Fin n → L, (∀ i, u i ∈ E ∧ 𝐯 O (u i) = 1) ∧ 𝐯 O a * 𝐯 O (hLabel D h) ≤ 𝐯 O (hLabel D u) := by
  classical
  obtain ⟨ι, _, e, p, q, r⟩ := t.split (D := D) m (univ.image h) (forall_mem_image.2 fun i _ => ⟨hE i, ne_zero_of_logJacobian_ne_zero2 z i⟩)
  obtain ⟨j, -, l⟩ := hermitianDomain2 _ _ (fun i => r _ (mem_image_of_mem h (mem_univ i))) z
  have z' := (𝐯 O).ne_zero_iff.1 ((valuation_pos z).trans_le l).ne'
  have termIndex : Injective j := fun i i' c => by_contra fun d => z' (Matrix.det_zero_of_row_eq d (congrArg (generatorPencil D ∘ e) c))
  have e1 : (Matrix.of fun i => coordWeight D (e (j i))).det = (∏ i, e (j i)) * (Matrix.of ((generatorPencil D ∘ e) ∘ j)).det :=
    ((Matrix.det_mul_column _ _).symm.trans (congrArg Matrix.det (Matrix.ext fun i a => mul_div_cancel₀ _ (p (j i)).2.1))).symm
  obtain ⟨u, s, l'⟩ := exists_unit_tuple_of_gradient_det (fun i => (p (j i)).imp_right And.right) (e1 ▸ mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (p _).2.1) z')
  refine ⟨u, s, le_trans ?_ l'⟩
  rw [e1, map_mul, ← q, ← prod_image (f := e) termIndex.injOn, map_prod, map_prod]
  exact mul_le_mul' (prod_le_prod_of_subset_of_le_one (subset_univ _) fun i _ _ => (O.valuation_le_one_iff _).2 (p i).2.2) l
def hMax2 {ι : Type} [Fintype ι] (O : ValuationSubring L) (s : ι → L) : O.ValueGroup := univ.sup fun i => 𝐯 O (s i)
theorem val_le_maxVal {ι : Type} [Fintype ι] (O : ValuationSubring L) (s : ι → L) (i : ι) : 𝐯 O (s i) ≤ hMax2 O s :=
  le_sup (f := fun i => 𝐯 O (s i)) (mem_univ i)
theorem exists_attains_maxVal {ι : Type} [Fintype ι] (s : ι → L) (h : hMax2 O s ≠ 0) : ∃ i, s i ≠ 0 ∧ hMax2 O s = 𝐯 O (s i) := by
  obtain ⟨i, -, e⟩ := exists_mem_eq_sup univ (nonempty_iff_ne_empty.2 fun z => h (by rw [hMax2, z]; rfl)) fun i => 𝐯 O (s i)
  exact ⟨i, (𝐯 O).ne_zero_iff.1 (e.symm.trans_ne h), e⟩

theorem exists_unit_logJacobian_bound [CharZero k] [IsAlgClosed L] {y : Fin n → L} (tb : IsTranscendenceBasis k y) (du : ∀ a b, D a (y b) = if a = b then 1 else 0)
    {A r l l' l'' : ℕ} {g : Fin r → L} {s : Fin l → L} {s' : Fin l' → L} {b : Fin l'' → L} (hy : ∀ i, y i ∈ E) (hg : ∀ i, g i ∈ E)
    (hs : ∀ i, s i ∈ E) (hs' : ∀ i, s' i ∈ E) (hb : ∀ i, b i ∈ E) (hAPos10 : 0 < A) (s0 : s ≠ 0) (st : ∀ a, ∀ x ∈ E, D a x ∈ E)
    (logJacobian_approx_holds : ∀ j (O : ValuationSubring L), (∀ c, algebraMap k L c ∈ O) → O ≠ ⊤ → ∃ z, hLabel D z ≠ 0 ∧ 𝐯 O (g j / hLabel D z) ^ A < hMax2 O s)
    (w : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → (∀ i, b i ∈ O) → hMax2 O s = hMax2 O s' ^ A) :
    ∃ U : Finset (Fin n → L), (∀ u ∈ U, hLabel D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → ∃ u ∈ U,
      (∀ i, 𝐯 O (u i) = 1) ∧ hMax2 O g ^ A ≤ 𝐯 O (hLabel D u) ^ A * (hMax2 O s * max 1 (hMax2 O b) ^ A) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  suffices H : ∀ O : ValuationSubring L, (∀ c, algebraMap k L c ∈ O) → ∃ (u : Fin n → L) (i : Fin l) (o : Option (Fin l'')), hLabel D u ≠ 0 ∧ s i ≠ 0 ∧
      o.elim 1 b ≠ 0 ∧ (∀ i, u i ∈ E ∧ 𝐯 O (u i) = 1) ∧ ∀ j, g j ^ A / (hLabel D u ^ A * (s i * o.elim 1 b ^ A)) ∈ O by
    classical
    obtain ⟨U, hU⟩ := hCompact2 (k := k) (fun (u : Fin n → L) O => (hLabel D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ (∀ i, 𝐯 O (u i) = 1) ∧
      hMax2 O g ^ A ≤ 𝐯 O (hLabel D u) ^ A * (hMax2 O s * max 1 (hMax2 O b) ^ A)) fun O o => by
        obtain ⟨u, i, β, u0, i0, hBetaNe5, p, q⟩ := H O o
        refine ⟨u, _, ((Set.finite_range u).union (Set.finite_range u⁻¹)).union (Set.finite_range _), Set.union_subset (Set.union_subset
          (Set.range_subset_iff.2 fun i => (O.valuation_le_one_iff _).1 (p i).2.le) (Set.range_subset_iff.2 fun i =>
            (O.valuation_le_one_iff _).1 (by rw [Pi.inv_apply, map_inv₀, (p i).2, inv_one]))) (Set.range_subset_iff.2 q),
          fun O' t => ⟨⟨u0, fun i => (p i).1⟩, fun i => ((O'.valuation_le_one_iff _).2 (t (.inl (.inl ⟨i, rfl⟩)))).antisymm
            ((inv_le_one₀ (valuation_pos (ne_zero_of_logJacobian_ne_zero2 u0 i))).1 ((map_inv₀ _ _).ge.trans ((O'.valuation_le_one_iff _).2 (t (.inl (.inr ⟨i, rfl⟩)))))),
              (eq_or_ne _ 0).elim (fun e => by rw [e, zero_pow hAPos10.ne']; exact zero_le) fun e => (exists_attains_maxVal g e).elim fun j e => e.2 ▸ ?_⟩⟩
        have := (valuation_le_of_comap_le O' (mul_ne_zero (pow_ne_zero _ u0) (mul_ne_zero i0 (pow_ne_zero _ hBetaNe5)))).2 (t (.inr ⟨j, rfl⟩))
        simp only [map_mul, map_pow] at this
        refine this.trans (mul_le_mul_right (mul_le_mul' (val_le_maxVal O' s i) (pow_le_pow_left' ?_ A)) _)
        exact β.casesOn ((map_one _).trans_le (le_max_left _ _)) fun j => (val_le_maxVal O' b j).trans (le_max_right _ _)
    exact ⟨U.filter fun u => hLabel D u ≠ 0 ∧ ∀ i, u i ∈ E, fun u m => (mem_filter.1 m).2, fun O o =>
      (hU O o).imp fun u m => ⟨mem_filter.2 ⟨m.1, m.2.1⟩, m.2.2⟩⟩
  intro O o
  by_cases c : O = ⊤ ∨ hMax2 O g = 0
  · have : ∀ i, ∃ t c : L, (t ∈ E ∧ t ∈ O) ∧ c ≠ 0 ∧ ∀ a, D a t = c * D a (y i) := fun i => (O.mem_or_inv_mem (y i)).elim
      (fun m => ⟨_, 1, ⟨hy i, m⟩, one_ne_zero, fun a => (one_mul _).symm⟩) fun m => ⟨_, _, ⟨inv_mem (hy i), m⟩,
        neg_ne_zero.2 (pow_ne_zero 2 (inv_ne_zero (tb.1.ne_zero i))), fun a => (D a).leibniz_inv _⟩
    choose t d p d0 q using this
    have z : (Matrix.of fun i => coordWeight D (t i)).det ≠ 0 := by
      rw [show (Matrix.of fun i => coordWeight D (t i)) = Matrix.diagonal d from Matrix.ext fun i a => by
        simp [coordWeight, q, du, Matrix.diagonal_apply, eq_comm], Matrix.det_diagonal]
      exact prod_ne_zero_iff.2 fun i _ => d0 i
    obtain ⟨u, p, q⟩ := exists_unit_tuple_of_gradient_det p z
    obtain ⟨i, i0⟩ := ne_iff.1 s0
    refine ⟨u, i, none, (𝐯 O).ne_zero_iff.1 ((valuation_pos z).trans_le q).ne', i0, one_ne_zero, p, fun j => c.elim (fun e => e.ge
      (ValuationSubring.mem_top _)) fun e => ?_⟩
    rw [(𝐯 O).zero_iff.1 (le_zero_iff.1 ((val_le_maxVal O g j).trans_eq e)), zero_pow hAPos10.ne', zero_div]
    exact zero_mem O
  obtain ⟨j, hStepAux5, hj⟩ := exists_attains_maxVal g (not_or.1 c).2
  obtain ⟨_, t⟩ := exists_top tb o (not_or.1 c).1
  obtain ⟨O₁, le, ne, htPos2⟩ := t.exists_coarsening_top
  have o₁ := fun c => le (o c)
  obtain ⟨z, z0, lt⟩ := logJacobian_approx_holds j O₁ o₁ ne
  obtain ⟨h, hE, l1⟩ := hermitianDomain2 (O := O₁) (T := (E : Set L)) (generatorPencil D) (generatorPencil D ∘ z) (fun i => pairModel_property (K := E) (fun m => by simpa using o₁ (m : k)⁻¹)
    (fun a => subset_span ⟨a, a.2, rfl⟩) ((tb.isAlgebraic_field.1 (z i)).tower_top_of_subalgebra_le (B := E.toSubalgebra)
      (adjoin_le_iff.2 (Set.range_subset_iff.2 hy)))) z0
  have h0 := (𝐯 O₁).ne_zero_iff.1 ((valuation_pos z0).trans_le l1).ne'
  obtain ⟨i, i0, hi⟩ := exists_attains_maxVal s (zero_le.trans_lt lt).ne'
  have placeFamilyExtension : g j / hLabel D h ∈ E := div_mem (hg j) (by
    rw [hLabel, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem E _) (prod_mem fun m _ => div_mem (st _ _ (hE _)) (hE _)))
  replace lt : 𝐯 O₁ (g j / hLabel D h) ^ A < 𝐯 O₁ (s i) := (pow_le_pow_left' (by
    rw [map_div₀, map_div₀]
    exact div_le_div_of_nonneg_left zero_le (valuation_pos z0) l1) A).trans_lt (hi ▸ lt)
  have hG7 := div_ne_zero hStepAux5 h0
  obtain ⟨a, β, hAMem16, a0, hBetaNe5, a1, m⟩ : ∃ (a : L) (β : Option (Fin l'')), a ∈ E ∧ a ≠ 0 ∧ β.elim 1 b ≠ 0 ∧ 𝐯 O₁ a < 1 ∧
      (g j / hLabel D h) ^ A / (a ^ A * (s i * β.elim 1 b ^ A)) ∈ O := by
    generalize g j / hLabel D h = G at placeFamilyExtension lt hG7
    by_cases q : ∀ i, b i ∈ O₁
    · have e := hi.symm.trans (w O₁ o₁ q)
      obtain ⟨m, hXi2, hm⟩ := exists_attains_maxVal (O := O₁) s' fun z => (valuation_pos i0).ne' (by rw [e, z, zero_pow hAPos10.ne'])
      rw [hm] at e
      have a1 : 𝐯 O₁ (G / s' m) < 1 := (map_div₀ _ _ _).trans_lt ((div_lt_one₀ (valuation_pos hXi2)).2 (lt_of_pow_lt_pow_left' A (e ▸ lt)))
      have hAMem16 := div_mem placeFamilyExtension (hs' m)
      refine (O.mem_or_inv_mem (s' m ^ A / s i)).elim (fun u => ⟨_, none, hAMem16, div_ne_zero hG7 hXi2, one_ne_zero, a1, ?_⟩) fun u =>
        ⟨_, none, mul_mem hAMem16 (div_mem (pow_mem (hs' m) A) (hs i)), mul_ne_zero (div_ne_zero hG7 hXi2) (div_ne_zero (pow_ne_zero _ hXi2) i0),
          one_ne_zero, by rwa [map_mul, map_div₀ _ (_ ^ _), map_pow, ← e, div_self (valuation_pos i0).ne', mul_one], ?_⟩
      · convert u using 1
        simp only [Option.elim, div_pow, one_pow]
        field_simp
      obtain ⟨A, rfl⟩ := Nat.exists_eq_add_one.2 hAPos10
      convert pow_mem u A using 1
      rw [mul_pow, pow_succ (_ / s i), inv_pow, div_pow G, Option.elim, one_pow]
      have := pow_ne_zero A (div_ne_zero (pow_ne_zero (A + 1) hXi2) i0)
      generalize (s' m ^ (A + 1) / s i) ^ A = x, pow_ne_zero (A + 1) hXi2 = hXiAux8, pow_ne_zero (A + 1) hG7 = hOneLe11 at this
      generalize s' m ^ (A + 1) = ξ, G ^ (A + 1) = G' at hXiAux8 hOneLe11
      field_simp
    obtain ⟨m, q⟩ := not_forall.1 q
    have base_specialization : b m ≠ 0 := fun z => q (z ▸ zero_mem O₁)
    refine ⟨_, some m, inv_mem (hb m), inv_ne_zero base_specialization, base_specialization, (map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀
      (not_le.1 (mt (O₁.valuation_le_one_iff _).1 q))), ?_⟩
    rw [Option.elim, mul_left_comm, ← mul_pow, inv_mul_cancel₀ base_specialization, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).1 (htPos2 _ (div_ne_zero (pow_ne_zero _ hG7) i0) (by
      rwa [map_div₀, map_pow, div_lt_one₀ (valuation_pos i0)])).2.1.le
  obtain ⟨u, p, q⟩ := (htPos2 a a0 a1).exists_unit_logJacobian_ge hAMem16 hE h0
  have u0 := (𝐯 O).ne_zero_iff.1 ((mul_pos (valuation_pos a0) (valuation_pos h0)).trans_le q).ne'
  refine ⟨u, i, β, u0, i0, hBetaNe5, p, fun j' => ?_⟩
  convert mul_mem m (pow_mem (mul_mem ((valuation_le_of_comap_le O u0).1 ((map_mul _ _ _).trans_le q))
    ((valuation_le_of_comap_le O hStepAux5).1 ((val_le_maxVal O g j').trans_eq hj))) A) using 1
  simp only [mul_pow, div_pow]
  field_simp

end
end DerivationHeights.Val
