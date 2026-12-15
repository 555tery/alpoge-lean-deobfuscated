/- Reading edition
Proves finiteness of the auxiliary test set and invariance of normalized coordinate orders
under equivalent normalized places and permutations, then combines two conditional inputs.
-/

import P.Arithmetic.Q.QuadrilateralLocalDichotomyStatements
import P.Arithmetic.Q.QuadrilateralValuationDataConstruction
import P.Arithmetic.P.PlaceOrdersAndZeroCriteria

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem finite_quadrilateral_test_set2 : (fourthPowerBaseSet D u).Finite := (finite_base_set u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => logDeriv2 D (u q.1 / u q.2)).union
    (Set.toFinite {secondDerivativeTerm D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem max_coordinate_of_equiv_valuation (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = n746359 v u) : w (u i) = n746359 w u :=
  valuation_eq_max_iff.2 fun j => (e _ _).1 (valuation_eq_max_iff.1 h j)
theorem normalized_order_eq_of_equiv_places (hu : ∀ i, u i ≠ 0) (hWitness : IsGeometricValuation K v) (hw :
    IsGeometricValuation K w) (e : v.IsEquiv w) {s t : F} (hs : secondaryOrder (v s) = 1)
    (ht : secondaryOrder (w t) = 1) (i : Fin 4) : normalizedCoordOrder v u i = normalizedCoordOrder w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, valuation_order_zero3] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → secondaryOrder (w g) = secondaryOrder (v g) * secondaryOrder (w s) := fun g hStepAux5 h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_order_nonneg2 hWitness).1 h)
    have a : secondaryOrder (v g) = secondaryOrder (v (s ^ n)) := by rw [map_pow,
        valuation_order_pow16 (valuation_pos_of_ne_zero v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((valuation_le_iff_order_ge3 hWitness hStepAux5 (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((valuation_le_iff_order_ge3 hWitness (pow_ne_zero n s0) hStepAux5).2 a.le)), map_pow,
          valuation_order_pow16 (valuation_pos_of_ne_zero w s0).ne', hn]
  have a := key t (fun z => by simp [z, valuation_order_zero3] at ht) (e.le_one_iff_le_one.2
      ((valuation_le_one_iff_order_nonneg2 hw).2 (by omega)))
  have b : secondaryOrder (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((valuation_le_one_iff_order_nonneg2 hw).1 (e.le_one_iff_le_one.1 ((valuation_le_one_iff_order_nonneg2 hWitness).2
        (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := exists_coordinate_eq_sup2 v u
  rw [normalizedCoordOrder, normalizedCoordOrder, ← max_coordinate_of_equiv_valuation e hk, ← hk,
      ← valuation_order_div3 (hu i) (hu k), ← valuation_order_div3 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (hu k))]; exact valuation_eq_max_iff.1 hk i), b, mul_one]
theorem normalized_order_comp_perm (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : normalizedCoordOrder v (u ∘ σ) i =
    normalizedCoordOrder v u (σ i) := by
  rw [normalizedCoordOrder, max_valuation_comp_perm]; rfl
end

theorem quadrilateral_bound_of_two_inputs (zLast : DirectionalBoundsFromTwoInputs) (localLift :
    OrderDichotomyFromLocalInput) : BoundsImplyZeroOrEight := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, hWitness, j, hj⟩ : ∃ v : Valuation F Γ, IsGeometricValuation K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v hWitness => by
      rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, hWitness, j, z⟩
    obtain ⟨i, j, h⟩ := s.exists_nondegenerate_index
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (logDeriv2 D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (valuation_pos_of_ne_zero v (s.ne l)).ne']
      exact (GaussNorm.PlaceOrders.exists_const_sub_lt_one_of_nontrivial_place hC hWitness (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (valuation_pos_of_ne_zero v (s.ne j))]) (y := logDeriv2 D (u i / u l))
        (by rw [logDeriv2, map_div₀, b, div_one]; exact hD.reg v hWitness _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have hSumMul2 : ∀ σ : Equiv.Perm (Fin 4), AtNormalizedPlaces K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [normalized_order_comp_perm]; exact f w a b _
  choose T₀ hUSpec3 hT using fun σ : Equiv.Perm (Fin 4) => localLift hE K F D _ (s.comp_perm σ) hC (hSumMul2 σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, overlapToInverseChart, hTSpec13, b1, b2, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), fourthPowerBaseSet D (u ∘ σ) ⊆ B) ∧ (∀ m,
          logDerivWronskian ((k 1 3)⁻¹ • D) (permutePairs m u) ∈ B) ∧
      (∀ δ q, quadrilateralTestSet D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q,
          extendedComparisonSet D δ q (u ∘ σ) ⊆ T δ q ∧
        fourthPowerComparisonSet D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), fourthPowerBaseSet D (u ∘ σ)) ∪ Set.range fun m => logDerivWronskian ((k 1 3)⁻¹ • D) (permutePairs m u),
      fun δ q => quadrilateralTestSet D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4),
          extendedComparisonSet D δ q (u ∘ σ) ∪ (fourthPowerComparisonSet D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => finite_quadrilateral_test_set2).union (Set.finite_range _), fun δ _ =>
          (finite_quadrilateral_test_set _ _ δ).union
        (Set.finite_iUnion fun σ => (finite_bounded_products _ _).union ((finite_bounded_products _ _).union (hUSpec3 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, growthBound_scale⟩ := hA B T overlapToInverseChart hTSpec13
  have prodB : ∀ σ : Equiv.Perm (Fin 4), DiophantineExamples.base_proof (u ∘ σ) ⊆ B := fun σ _ h => b1 σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => prodB 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := growthBound_scale v hWitness (by_contra fun c =>
      hj.not_ge ((valuation_le_iff_order_ge3 hWitness (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < n746359 v' u := (valuation_le_coordinate_sup _ _ _).lt_of_ne fun z =>
      hj.not_ge (valuation_eq_max_iff.1 (max_coordinate_of_equiv_valuation e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (logDeriv2 D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, agreesWithPlaceOn (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w →
      ∀ i, normalizedCoordOrder w u i = 0 ∨ normalizedCoordOrder w u i = 8 := by
    by_cases z : HasSubmaximalPairing D (C.S C.root).projectedUnitValuation u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, hSigmaNonneg, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          DiophantineExamples.o153732 D (C.S C.root).projectedUnitValuation (u ∘ σ) < DiophantineExamples.f670928 D
              (C.S C.root).projectedUnitValuation (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm,
            hi.trans_eq (derivative_bound_comp_perm _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.comp_perm σ) (hSumMul2 σ) B (prodB σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, UniformValuationHypotheses (u ∘ σ) (C.S y) L Θ ∧ SeventhPowerBound (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (b1 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [max_valuation_comp_perm, Function.comp_apply, hSigmaNonneg], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.comp_perm σ) (hSumMul2 σ) B (b1 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [normalized_order_comp_perm, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, extendedComparisonSet D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : DiophantineExamples.base_proof u ⊆ B := prodB 1
      obtain ⟨hNormHeight2, L, hNonneg2, hCoordAux, hL⟩ := zLast hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).exists_nondegenerate_index s bu
      obtain ⟨E, θ, η, t, h⟩ := exists_quadrilateral_data s f (fun m => ⟨ub m, b2 m⟩) t1 hl ⟨⟨x, (C.nonempty_dir s bu x).some⟩, mv⟩
        (fun e m a i => hNormHeight2 e.1 e.2 m i a) hNonneg2 hCoordAux hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.second_joint_eq_zero_or_eight (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, secondaryOrder (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := growthBound_scale w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [normalized_order_eq_of_equiv_places s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 w u
    left
    rw [normalizedCoordOrder, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end ArithmeticCore.QuadrilateralBound
