/- Reading edition
Combines local determinant bounds at places, factorial valuation estimates, averaging over
Galois automorphisms and height comparisons to assemble the determinant input statement
for generic sequences.
-/

module
public import P.Arithmetic.P.PlacesOverPrimesAndNormalizedOrders

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms.HeightBoundFromLocalEstimates
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def AdmissibleLocalOrbitIndices (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (w : pairConsistencyIndicator L) (q : ℕ) (H : Fin s → OrbitIndex d) : Prop :=
  Over w q ∧ jacobian5 ζ x g H ≠ 0 ∧ (∀ a, (H a).IsAdmissible12) ∧ (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
    (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IsInertiaGenerator w γ ∧ RealizesPermutation ζ x γ π ∧ ∀ a, (H a).perm = π)

def embeddingPerm2 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) :=
  σ.trans ((AlgEquiv.arrowCongr AlgEquiv.refl γ).trans σ.symm)

theorem embedding_perm_apply (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    σ (embeddingPerm2 σ γ i) y = γ (σ i y) := by
  simp [embeddingPerm2]

theorem nonunit_base_indicator_le_one (ζ : L) (x : Fin d → L) (w : pairConsistencyIndicator L) (H : Fin s → OrbitIndex d) : nonunitBaseIndicator ζ x w H ≤ 1 := by
  unfold nonunitBaseIndicator
  split_ifs <;> norm_num

theorem base_ne_zero_of_jacobian_det_ne_zero {ζ : L} {x : Fin d → L} {g : Fin d → Fin s → L} {H : Fin s → OrbitIndex d}
    (h : jacobian5 ζ x g H ≠ 0) (a : Fin s) : (H a).base_proof ζ x ≠ 0 := fun h0 =>
  h (Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h0])

theorem padicVal_factorial_mul_log_le {q : ℕ} (hq : q.Prime) (d : ℕ) :
    (padicValNat q d.factorial : ℝ) * Real.log q ≤ d := by
  haveI := Fact.mk hq
  have h1 : (q - 1) * padicValNat q d.factorial ≤ d := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h2 : ((q : ℝ) - 1) * padicValNat q d.factorial ≤ d := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rwa [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at this
  have h3 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos)
  nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat q d.factorial)]

theorem local_determinant_log_lower_bound [IsGalois ℚ L] (hT : InertiaGeneratorForLargePrimes) (hF : Approximation3.InertiaFixedValuationInteger) (hI : InertiaPowerFixesEmbedding) (hL : LocalOrbitDeterminantBound)
    (hC : ArchimedeanOrbitDeterminantBound) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hd : d ≤ Nat.card (L ≃ₐ[ℚ] L)) (hG : ForGenericSequence ζ (fun i => σ i x₀) g) (hΔ : (Matrix.of fun a => g (A a)).det ≠ 0)
    {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {P : Fin d → pairConsistencyIndicator F} (hP : ∀ i, NestedPowerBound (σ i) w (P i)) :
    ∃ H, AdmissibleLocalOrbitIndices ζ (fun i => σ i x₀) g w q H ∧
      (∑ a, (localContribution (normalizedValue2 w q) (σ (A a) x₀) - ramificationWeight2 (P (A a)) q x₀) - normalizedValue2 w q (Matrix.of fun a => g (A a)).det) *
          Real.log q - (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) : ℝ) else 0) ≤
        (-normalizedValue2 w q (jacobian5 ζ (fun i => σ i x₀) g H) - nonunitBaseIndicator ζ (fun i => σ i x₀) w H) * Real.log q := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  split_ifs with hq
  · obtain ⟨exists_fourth_roots, c, hc, hab⟩ := exists_absval_log_eq_normalized_order hw
    obtain ⟨H, hH, hIndexJ, hle⟩ := hC L ζ (fun i => σ i x₀) g A exists_fourth_roots hG.ne hΔ
    refine ⟨H, ⟨hw, hIndexJ, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd hq h.not_ge⟩, ?_⟩
    have hc0 : 0 < c := (Real.log_pos one_lt_two).trans_le hc
    have hWeightLeFour : ∀ y, localContribution (fun y => -Real.log (exists_fourth_roots y)) y = c * localContribution (normalizedValue2 w q) y := fun y => by
      rw [local_valuation_contribution_eq_add_max, local_valuation_contribution_eq_add_max, hab, hab, mul_add, mul_max_of_nonneg _ _ hc0.le, mul_zero]
    have hN := hab (d.factorial : ℕ)
    rw [normalized_order_natCast_eq_padicVal hw d.factorial_ne_zero] at hN
    have hJ' := hab (jacobian5 ζ (fun i => σ i x₀) g H)
    simp only [hWeightLeFour, ← Finset.mul_sum] at hle
    rw [hab] at hle
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : ∑ a, localContribution (normalizedValue2 w q) (σ (A a) x₀) - s * (1 + padicValNat q d.factorial) ≤
        normalizedValue2 w q (Matrix.of fun a => g (A a)).det - normalizedValue2 w q (jacobian5 ζ (fun i => σ i x₀) g H) := by
      refine le_of_mul_le_mul_left ?_ hc0
      have e1 : Real.log (exists_fourth_roots (d.factorial : ℕ)) = -(c * padicValNat q d.factorial) := by linarith
      rw [e1] at hle
      nlinarith [mul_le_mul_of_nonneg_left hc hs]
    have hLogBound5 : 0 ≤ ∑ a, ramificationWeight2 (P (A a)) q x₀ := Finset.sum_nonneg fun a _ => ramification_weight_nonneg ((hP _).over hw) x₀
    have h1 := padicVal_factorial_mul_log_le hw.1 d
    have h2 : Real.log q ≤ Nat.card (L ≃ₐ[ℚ] L) :=
      (Real.log_le_self (Nat.cast_nonneg q)).trans (by exact_mod_cast hq)
    have h3 : (d : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
    rw [Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_right key hlog, mul_nonneg hLogBound5 hlog,
      mul_le_mul_of_nonneg_right (nonunit_base_indicator_le_one ζ (fun i => σ i x₀) w H) hlog,
      mul_le_mul_of_nonneg_left (h1.trans h3) hs, mul_le_mul_of_nonneg_left h2 hs]
  · have hq' := not_le.1 hq
    obtain ⟨γ, hγ⟩ := hT L w q hw hq'
    have hqAux : d < q := hd.trans_lt hq'
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hw.1).2 fun h => hqAux.not_ge ((Nat.Prime.dvd_factorial hw.1).1 h)
    have hA : RealizesPermutation ζ (fun i => σ i x₀) γ (embeddingPerm2 σ γ) :=
      ⟨inertia_fixes_coprime_root_of_unity hw hcop d.factorial_ne_zero hG.prim.pow_eq_one hγ.1, fun i => (embedding_perm_apply σ γ i x₀).symm⟩
    have hpos : ∀ i, 0 < ord2 (P i) (q : F) := fun i => valuation_prime_pos ((hP i).over hw)
    obtain ⟨H, hH, hIndexJ, hle⟩ := hL hF L ζ (fun i => σ i x₀) g A w q γ (embeddingPerm2 σ γ)
      (fun i => (ord2 (P i) (q : F)).toNat) hG hw hqAux hγ hA
      (fun i => ⟨by have := hpos i; omega, hI L F (σ i) w (P i) q γ hw hγ (hP i).valuation_lt_one_iff4 x₀⟩) hΔ
    refine ⟨H, ⟨hw, hIndexJ, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, _, hγ, hA, fun a => (hH a).1⟩⟩, ?_⟩
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ hlog
    have hLogBound5 : ∀ i, ramificationWeight2 (P i) q x₀ =
        if w.valuation L (σ i x₀) = 1 ∧ w.valuation L (1 - σ i x₀) = 1 then
          1 - 1 / (((ord2 (P i) (q : F)).toNat : ℕ) : ℝ) else 1 := fun i => by
      have e1 : (((ord2 (P i) (q : F)).toNat : ℕ) : ℝ) = ord2 (P i) (q : F) := by
        exact_mod_cast Int.toNat_of_nonneg (hpos i).le
      rw [ramificationWeight2, e1]
      refine if_congr ?_ rfl rfl
      rw [(hP i).valuation_eq_one_iff5, (hP i).valuation_eq_one_iff5, map_sub, map_one, Valuation.map_sub_swap]
    simp only [hLogBound5]
    linarith

theorem exists_sum_le_card_mul_value {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∃ a, ∑ b, f b ≤ Nat.card G * f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  refine ⟨a, (Finset.sum_le_card_nsmul _ _ _ fun b _ => ha b).trans_eq ?_⟩
  simp

theorem card_mul_averaged_place_sum_eq (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ) {φ : ℝ → ℝ} (hφ : φ 0 = 0) {y : L}
    {S : Finset Nat.Primes} (hS : ∀ q ∉ S, ∀ γ : L ≃ₐ[ℚ] L, (w q).valuation L (γ y) = 1) :
    Nat.card (L ≃ₐ[ℚ] L) * galoisLocalAverage w τ φ y =
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, φ (normalizedValue2 (w q) q (γ y)) * Real.log q + ∑ γ : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (γ y)‖) := by
  have hn : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [galoisLocalAverage, mul_div_cancel₀ _ hn]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  intro q hq
  by_contra h
  exact hq (Finset.sum_eq_zero fun γ _ => by rw [normalized_valuation_eq_zero_of_unit (hS q h γ), hφ, zero_mul])

theorem height_le_height_one_sub_add_log_two (x : F) : StatementData.ht x ≤ StatementData.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le (-(1 - x)) (1 : F)
  rw [Height.logHeight₁_one, Height.logHeight₁_neg, totalWeight_eq_finrank, neg_sub, sub_add_cancel] at h
  rw [StatementData.ht, StatementData.ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem sum_ite_le_succ_mul (S : Finset Nat.Primes) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q ∈ S, (if (q : ℕ) ≤ n then c else 0) ≤ (n + 1) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ n) (t := Finset.range (n + 1))
    (fun q : Nat.Primes => (q : ℕ)) (fun q hq => by simpa [Nat.lt_succ_iff] using (Finset.mem_filter.1 hq).2)
    (fun a _ b _ h => Subtype.ext h)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem exists_finset_primes_unit_valuation {ι : Type} [Finite ι] (y : ι → L) :
    ∃ S : Finset Nat.Primes, ∀ q ∉ S, ∀ w : pairConsistencyIndicator L, Over w q → ∀ i, y i ≠ 0 → w.valuation L (y i) = 1 := by
  have h := Set.finite_iUnion fun i : {i // y i ≠ 0} => finite_primes_with_nonunit_valuation i.2
  refine ⟨h.toFinset, fun q hq w hw i hi => ?_⟩
  by_contra h1
  exact hq (h.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨i, hi⟩, w, hw, h1⟩))

end ArithmeticCore.UniformSelection.PolyNorms.HeightBoundFromLocalEstimates

open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms.HeightBoundFromLocalEstimates NumberField in
theorem ArithmeticCore.UniformSelection.PolyNorms.bound_of_auxiliary_estimates : ArithmeticCore.UniformSelection.PolyNorms.HeightDescentOfLocalBounds := by
  intro hT hF hI hL hC hProductBound27 hCount4 hHeightBound2 hRadical5 L F _ _ _ _ _ d s σ x₀ ζ g A hd hG hΔ
  classical
  have hdPos : 0 < d := hd ▸ Module.finrank_pos
  have hdn : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_le_card_galois_aut (σ ⟨0, hdPos⟩)
  have hx0 : x₀ ≠ 0 := fun h => (hG.ne ⟨0, hdPos⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hG.ne ⟨0, hdPos⟩).2 (by simp [h])
  have hxLower : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  set Δ := (Matrix.of fun a => g (A a)).det with hDeltaDef2
  choose w₀ hw₀ using fun q : Nat.Primes => exists_place_over_prime (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose w hw using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) => exists_place_under_embedding (γ : L →ₐ[ℚ] L) (w₀ q)
  choose P hP using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) (i : Fin d) => exists_place_under_embedding (σ i) (w q γ)
  choose H hH hfin using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) =>
    local_determinant_log_lower_bound hT hF hI hL hC σ x₀ ζ g A hdn hG hΔ ((hw q γ).over (hw₀ q)) (hP q γ)
  choose sigmaImage hIntegralInv2 hJi hinf using fun γ : L ≃ₐ[ℚ] L =>
    hC L ζ (fun i => σ i x₀) g A (place (τ₀.comp (γ : L →+* L))) hG.ne hΔ
  choose γ hγ using fun q : Nat.Primes => exists_sum_le_card_mul_value fun γ : L ≃ₐ[ℚ] L =>
    (-normalizedValue2 (w q γ) q (jacobian5 ζ (fun i => σ i x₀) g (H q γ)) - nonunitBaseIndicator ζ (fun i => σ i x₀) (w q γ) (H q γ)) *
      Real.log (q : ℕ)
  obtain ⟨γi, hInvMem⟩ := exists_sum_le_card_mul_value fun γ : L ≃ₐ[ℚ] L =>
    Real.log ‖τ₀ (γ (jacobian5 ζ (fun i => σ i x₀) g (sigmaImage γ)))‖
  refine ⟨fun q => w q (γ q), fun q => H q (γ q), τ₀.comp (γi : L →+* L), sigmaImage γi, fun q => hH q (γ q), hJi γi,
    hIntegralInv2 γi, ?_⟩
  obtain ⟨S, hS⟩ := exists_finset_primes_unit_valuation (ι := (Unit ⊕ Fin d ⊕ Fin d) ⊕ (Fin s → OrbitIndex d) ⊕ OrbitIndex d)
    (Sum.elim (Sum.elim (fun _ => Δ) (Sum.elim (fun i => σ i x₀) fun i => σ i (1 - x₀)))
      (Sum.elim (jacobian5 ζ (fun i => σ i x₀) g) fun b => b.base_proof ζ fun i => σ i x₀))
  have hS' := fun q hq γ i hi => ((hw q γ).valuation_eq_one_iff5 _).1 (hS q hq _ ((hw q γ).over (hw₀ q)) i hi)
  set n : ℝ := (Nat.card (L ≃ₐ[ℚ] L) : ℝ) with hn
  have hnNonneg : 0 < n := Nat.cast_pos.2 Nat.card_pos
  have hcard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = n := by rw [hn, Nat.card_eq_fintype_card]
  have hDisc2 := card_mul_averaged_place_sum_eq w₀ τ₀ (φ := id) rfl fun q hq γ => hS' q hq γ (.inl (.inl ())) hΔ
  have ex := fun i => card_mul_averaged_place_sum_eq w₀ τ₀ (φ := id) rfl fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inl i))) (hG.ne i).1
  have hEq8 := fun i => card_mul_averaged_place_sum_eq w₀ τ₀ (φ := fun v => max v 0) (max_self 0) fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inr i))) ((map_ne_zero (σ i)).2 hxLower)
  simp only [Sum.elim_inl, Sum.elim_inr, id, ← hn] at hDisc2 ex hEq8
  rw [hProductBound27 L w₀ τ₀ _ hw₀ hΔ] at hDisc2
  have coord : ∀ i, n * (StatementData.ht x₀ - Real.log 2 - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d) ≤
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, (localContribution (normalizedValue2 (w q γ) q) (σ i x₀) - ramificationWeight2 (P q γ i) q x₀) * Real.log (q : ℕ) +
        ∑ γ : L ≃ₐ[ℚ] L, localContribution (fun y => -Real.log ‖τ₀ (γ y)‖) (σ i x₀) := fun i => by
    have h1 := ex i
    rw [hProductBound27 L w₀ τ₀ _ hw₀ (hG.ne i).1] at h1
    have h2 := mul_le_mul_of_nonneg_left (hHeightBound2 hCount4 L F (σ i) w₀ τ₀ _ hw₀ hxLower) hnNonneg.le
    rw [hEq8 i] at h2
    have h3 := hRadical5 hCount4 L F (σ i) w₀ x₀ (fun q γ => P q γ i) S hw₀ hx0 hx1 fun q γ y =>
      ((hP q γ i).valuation_lt_one_iff4 y).trans ((hw q γ).valuation_lt_one_iff4 _)
    rw [div_le_iff₀ hnNonneg, hd] at h3
    have h4 : ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, ramificationWeight2 (P q γ i) q x₀ * Real.log (q : ℕ) ≤
        (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) * n := by
      simp only [finsum_eq_sum_of_fintype] at h3
      convert h3 using 4
      rw [ramificationWeight2]
    have h5 := mul_le_mul_of_nonneg_left (height_le_height_one_sub_add_log_two x₀) hnNonneg.le
    have e1 : 1 - σ i x₀ = σ i (1 - x₀) := by rw [map_sub, map_one]
    simp only [local_valuation_contribution_eq_add_max, e1, (hw _ _).normalized_order_comp_eq, AlgEquiv.coe_algHom, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    linarith
  have hsupp : ∑ᶠ q : Nat.Primes, (-normalizedValue2 (w q (γ q)) q (jacobian5 ζ (fun i => σ i x₀) g (H q (γ q))) -
      nonunitBaseIndicator ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q))) * Real.log (q : ℕ) = ∑ q ∈ S, _ :=
    finsum_eq_sum_of_support_subset _ fun q hq => by
      by_contra h
      have hu := hS q h _ (hH q (γ q)).1
      refine hq ?_
      have e1 := normalized_valuation_eq_zero_of_unit (q := q) (hu (.inr (.inl (H q (γ q)))) (hH q (γ q)).2.1)
      have e2 : nonunitBaseIndicator ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q)) = 0 :=
        if_pos fun a => hu (.inr (.inr (H q (γ q) a))) (base_ne_zero_of_jacobian_det_ne_zero (hH q (γ q)).2.1 a)
      simp only [Sum.elim_inl, Sum.elim_inr] at e1
      simp only [e1, e2, neg_zero, sub_zero, zero_mul]
  rw [hsupp]
  refine le_of_mul_le_mul_left ?_ hnNonneg
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLogTwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have a1 := Finset.sum_le_sum fun q (_ : q ∈ S) => (Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hfin q γ).trans (hγ q)
  have a2 : ∑ γ : L ≃ₐ[ℚ] L, (∑ a, localContribution (fun y => -Real.log ‖τ₀ (γ y)‖) (σ (A a) x₀) - s -
      -Real.log ‖τ₀ (γ Δ)‖) ≤ n * Real.log ‖τ₀ (γi (jacobian5 ζ (fun i => σ i x₀) g (sigmaImage γi)))‖ := by
    refine (Finset.sum_le_sum fun γ _ => ?_).trans hInvMem
    have h := hinf γ
    simp only [place_apply, RingHom.comp_apply, RingHom.coe_coe, map_natCast, Complex.norm_natCast] at h
    nlinarith [mul_nonneg hs (Real.log_natCast_nonneg d.factorial), mul_le_mul_of_nonneg_left hLogTwo hs]
  have a3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => coord (A a)
  have hMulLeftLe := sum_ite_le_succ_mul S (Nat.card (L ≃ₐ[ℚ] L)) (c := 2 * (s + 1) * n) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at a3
  have e1 : ∀ q : Nat.Primes, ∑ γ : L ≃ₐ[ℚ] L,
      ((∑ a, (localContribution (normalizedValue2 (w q γ) q) (σ (A a) x₀) - ramificationWeight2 (P q γ (A a)) q x₀) - normalizedValue2 (w q γ) q Δ) * Real.log (q : ℕ) -
        if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0) =
      ∑ a, ∑ γ : L ≃ₐ[ℚ] L, (localContribution (normalizedValue2 (w q γ) q) (σ (A a) x₀) - ramificationWeight2 (P q γ (A a)) q x₀) * Real.log (q : ℕ) -
        ∑ γ : L ≃ₐ[ℚ] L, normalizedValue2 (w₀ q) q (γ Δ) * Real.log (q : ℕ) -
        n * if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0 := fun q => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sub_mul, Finset.sum_mul, (hw q γ).normalized_order_comp_eq q Δ]
    rfl
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at a1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at a2
  have hMulRightLe := mul_le_mul_of_nonneg_left hMulLeftLe hnNonneg.le
  have hGrowth10 : n * (s * Real.log 2) ≤ n * s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs hLogTwo) hnNonneg.le
  have a7 : n * (2 * s + (n + 1) * (2 * (s + 1) * n)) ≤ n * (4 * (s + 1) * (n + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs hnNonneg.le, mul_nonneg hs (sq_nonneg n), sq_nonneg n]) hnNonneg.le
  change _ ≤ n * (_ + Real.log ‖τ₀ (γi (jacobian5 ζ (fun i => σ i x₀) g (sigmaImage γi)))‖)
  rw [← hn] at hMulRightLe
  linarith
