/- Reading edition
Proves value-group surjectivity from an algebraically closed base field onto component
valuations via power cancellation, lifts linear independence from residue extensions to
the function field, and deduces that component residue fields are function fields.
-/

import P.Arithmetic.G.GaussNormOnComponents

noncomputable section
namespace ArithmeticCore.Pipeline.ComponentValuations
open IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem exists_common_polynomial_denominator3 {t : L} (ht : Transcendental K t) {ι : Type} (s : Finset ι) (a : ι → K⟮t⟯) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ i ∈ s, ∃ q : K[X], aeval t q = algebraMap K⟮t⟯ L (a i) * aeval t D := by
  classical
  obtain ⟨_, _, _, _, e⟩ := coordinateData.V.exists_polynomial_fraction_tower (k := K) (F := L) ht
  obtain ⟨⟨D, hD⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K[X]) (s.image a)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun i hi => ?_⟩
  obtain ⟨q, hq⟩ := h (a i) (Finset.mem_image_of_mem a hi)
  refine ⟨q, ?_⟩
  have := congrArg (algebraMap K⟮t⟯ L) hq
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, e, e] at this
  rw [this, mul_comm]

theorem sum_mem_and_residue_sum (V : ResidualTranscendentalValuation L W) {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ V.V) :
    (∑ i ∈ s, f i) ∈ V.V ∧ V.reduce2 (∑ i ∈ s, f i) = ∑ i ∈ s, V.reduce2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, V.residue_zero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h0 h1, by rw [V.residue_add2 h0 h1, h2]⟩

theorem eq_of_pow_eq_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u w : Γ} {n : ℕ} (hn : n ≠ 0)
    (h : u ^ n = w ^ n) : u = w := by
  rcases lt_trichotomy u w with h' | h' | h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne
  · exact h'
  · exact absurd h (pow_lt_pow_left₀ h' zero_le hn).ne'

theorem exists_val_eq_base_of_pow_eq [IsAlgClosed K] (V : ResidualTranscendentalValuation L W) {x : L} (x0 : x ≠ 0) {ci powAct : K} (hci : ci ≠ 0) {i j : ℕ}
    (hij : j < i) (h : V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ i =
      V.V.valuation (algebraMap K L powAct) * V.V.valuation x ^ j) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = j + (m + 1) := ⟨i - j - 1, by omega⟩
  have hx : V.V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 x0
  have hCoord8 : V.V.valuation (algebraMap K L ci) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hci)
  rw [pow_add] at h
  have h' : (V.V.valuation (algebraMap K L ci) * V.V.valuation x ^ (m + 1)) * V.V.valuation x ^ j =
      V.V.valuation (algebraMap K L powAct) * V.V.valuation x ^ j := by
    rw [← h, mul_assoc, mul_comm (V.V.valuation x ^ (m + 1))]
  have h2 := mul_right_cancel₀ (pow_ne_zero j hx) h'
  have h3 : V.V.valuation x ^ (m + 1) = V.V.valuation (algebraMap K L powAct) / V.V.valuation (algebraMap K L ci) :=
    eq_div_of_mul_eq hCoord8 (by rw [mul_comm]; exact h2)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (powAct / ci) (Nat.succ_pos m)
  refine ⟨b, eq_of_pow_eq_of_ne_zero (Nat.succ_ne_zero m) ?_⟩
  rw [h3, ← map_pow, ← map_pow, hb, map_div₀, map_div₀]

theorem exists_scalar_valuation_eq [IsAlgClosed K] [coordinateData.V.hasGraphSizeBound K L] [IsAlgClosed (ResidueField W)] (V : ResidualTranscendentalValuation L W) (x : L) :
    ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a) := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := V.hundred_le_lam
  have hStepError := transcendental_of_residue_transcendental2 V ht
  have := coordinateData.V.finite_dimensional_over_parameter hStepError
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) x
  obtain ⟨D, hD, hq⟩ := exists_common_polynomial_denominator3 hStepError (Finset.range (p.natDegree + 1)) (fun i => p.coeff i)
  choose! q hq using hq
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), aeval t (q i) * x ^ i = 0 := by
    calc _ = ∑ i ∈ Finset.range (p.natDegree + 1), aeval t D * (p.coeff i • x ^ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, ← aeval_eq_sum_range, hpx, mul_zero]
  have hNonzero : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i ≠ 0 → aeval t (q i) * x ^ i ≠ 0 :=
    fun i hi hc => by
      rw [hq i hi]
      exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hc) fun e => hStepError ⟨D, hD, e⟩) (pow_ne_zero _ x0)
  have hVal2 : ∀ i, aeval t (q i) * x ^ i ≠ 0 → ∃ c : K, c ≠ 0 ∧
      V.V.valuation (aeval t (q i) * x ^ i) = V.V.valuation (algebraMap K L c) * V.V.valuation x ^ i :=
    fun i h => by
      have hqPos2 : q i ≠ 0 := by rintro e; rw [e, map_zero, zero_mul] at h; exact h rfl
      obtain ⟨c, c0, hc, -⟩ := exists_scalar_bounding_coeff_valuation V ht (q i) hqPos2
      exact ⟨c, c0, by rw [map_mul, map_pow, hc]⟩
  have hlm := Finset.self_mem_range_succ p.natDegree
  obtain ⟨one_le_I_two, hi1, hmax⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => V.V.valuation (aeval t (q i) * x ^ i)) ⟨_, hlm⟩
  have hlead := hNonzero _ hlm (by rwa [coeff_natDegree, Ne, leadingCoeff_eq_zero])
  have h1 : aeval t (q one_le_I_two) * x ^ one_le_I_two ≠ 0 := fun e =>
    hlead ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hlm).trans (by rw [e, map_zero])) zero_le))
  obtain ⟨j, -, hji, hjNe⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ one_le_I_two ∧
      V.V.valuation (aeval t (q j) * x ^ j) = V.V.valuation (aeval t (q one_le_I_two) * x ^ one_le_I_two) := by
    by_contra! H
    have hlt : ∀ j ∈ (Finset.range (p.natDegree + 1)).erase one_le_I_two,
        V.V.valuation (aeval t (q j) * x ^ j) < V.V.valuation (aeval t (q one_le_I_two) * x ^ one_le_I_two) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
        (H j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hl := Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h1) hlt
    have e2 := congrArg V.V.valuation hsum
    rw [← Finset.add_sum_erase _ _ hi1, Valuation.map_add_eq_of_lt_left _ hl, map_zero] at e2
    exact (Valuation.ne_zero_iff _).2 h1 e2
  have hj0 : aeval t (q j) * x ^ j ≠ 0 := fun e => by
    rw [e, map_zero, eq_comm, Valuation.zero_iff] at hjNe; exact h1 hjNe
  obtain ⟨ci, hInvNeZero2, hci⟩ := hVal2 one_le_I_two h1
  obtain ⟨powAct, hjSpec4, hcj⟩ := hVal2 j hj0
  rw [hci, hcj] at hjNe
  rcases lt_or_gt_of_ne hji with h | h
  · exact exists_val_eq_base_of_pow_eq V x0 hInvNeZero2 h hjNe.symm
  · exact exists_val_eq_base_of_pow_eq V x0 hjSpec4 h hjNe

theorem linear_independent_lift_of_residue [IsAlgClosed K] [coordinateData.V.hasGraphSizeBound K L] [IsAlgClosed (ResidueField W)] (V : ResidualTranscendentalValuation L W) {t : L}
    (ht : HasTranscendentalResidue K V.V t) (s : Finset V.residueField4)
    (hs : LinearIndependent (ResidueField W)⟮V.reduce2 t⟯ fun i : s => (i : V.residueField4))
    (l : V.residueField4 → L) (hl : ∀ y, l y ∈ V.V ∧ V.reduce2 (l y) = y) : LinearIndependent K⟮t⟯ fun i : s => l i := by
  classical
  have hStepError := transcendental_of_residue_transcendental2 V ht
  have hτ := (label_symmetry_iff_transcendental_residue V t).1 ht
  rw [linearIndependent_iff'] at hs ⊢
  intro s' g hg i0 hiBound3
  by_contra hg0
  obtain ⟨D, hD, hq⟩ := exists_common_polynomial_denominator3 hStepError s' g
  choose! q hq using hq
  have hrel : ∑ i ∈ s', aeval t (q i) * l i = 0 := by
    calc _ = ∑ i ∈ s', aeval t D * (g i • l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i hi, Algebra.smul_def]; ring
      _ = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have hqPos2 : q i0 ≠ 0 := fun e => by
    have := hq i0 hiBound3
    rw [e, map_zero, eq_comm] at this
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hg0) (fun e => hStepError ⟨D, hD, e⟩) this
  obtain ⟨c, -, p, hp, one_le_I_two, hi1, n, hn⟩ := exists_normalized_polynomial_family (W := W) s' q ⟨i0, hiBound3, hqPos2⟩
  have hmem : ∀ i ∈ s', aeval t ((p i).map W.subtype) * l i ∈ V.V := fun i _ =>
    mul_mem (red_aeval V ht.1 (p i)).1 (hl i).1
  have hSumZero3 : ∑ i ∈ s', aeval t ((p i).map W.subtype) * l i = 0 := by
    calc _ = ∑ i ∈ s', algebraMap K L c⁻¹ * (aeval t (q i) * l i) :=
          Finset.sum_congr rfl fun i hi => by rw [hp i hi, map_mul, aeval_C, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrel, mul_zero]
  have hReductionBound := (sum_mem_and_residue_sum V s' _ hmem).2
  rw [hSumZero3, V.residue_zero] at hReductionBound
  have h0 : ∑ i ∈ s', aeval (AdjoinSimple.gen (ResidueField W) (V.reduce2 t)) ((p i).map (residue W)) •
      (i : V.residueField4) = 0 := by
    rw [hReductionBound]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [V.residue_mul2 (red_aeval V ht.1 (p i)).1 (hl i).1, (red_aeval V ht.1 (p i)).2, (hl i).2,
      Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have key := congrArg (algebraMap _ V.residueField4) (hs s' _ h0 one_le_I_two hi1)
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at key
  refine hτ ⟨(p one_le_I_two).map (residue W), fun e => ?_, key⟩
  have := congrArg (fun r => r.coeff n) e
  simp [coeff_map, hn] at this

theorem residue_field_has_graph_size_bound [IsAlgClosed K] [coordinateData.V.hasGraphSizeBound K L] [IsAlgClosed (ResidueField W)] (V : ResidualTranscendentalValuation L W) :
    coordinateData.V.hasGraphSizeBound (ResidueField W) V.residueField4 := by
  obtain ⟨t, ht⟩ := V.hundred_le_lam
  have := coordinateData.V.finite_dimensional_over_parameter (transcendental_of_residue_transcendental2 V ht)
  choose l hLamBound2 hLogTwo3 using V.reduce_surjective5
  refine ⟨⟨V.reduce2 t, (label_symmetry_iff_transcendental_residue V t).1 ht, ?_⟩⟩
  refine Module.rank_lt_aleph0_iff.1 ((_root_.rank_le (n := finrank K⟮t⟯ L) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  have := (linear_independent_lift_of_residue V ht s hs l fun y => ⟨hLamBound2 y, hLogTwo3 y⟩).fintype_card_le_finrank
  simpa using this

end ArithmeticCore.Pipeline.ComponentValuations
