/- Reading edition
Uses products of finite place norms to clear denominators row by row and bounds the
resulting coefficient sizes and logarithmic multipliers using the field degree and height.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem one_lt_residue_field_size (v : FinitePlace K) : 1 < placeNorm2 v := by
  unfold placeNorm2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem exists_finite_place_eq_residue_size_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = placeNorm2 v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [placeNorm2]

private theorem finite_place_nat_cast_le_one12 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem finite_place_abs_norm_mul_residue_size_le_one (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * placeNorm2 v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := one_lt_residue_field_size v
  have hNormNeZero : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := exists_finite_place_eq_residue_size_zpow v hNormNeZero
  rw [hk] at hlt ⊢
  have hkNeg2 : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc placeNorm2 v ^ k * placeNorm2 v = placeNorm2 v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem is_integral_of_finite_places_le_one {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem one_le_finite_norm_cons_one2 (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem one_le_infinite_norm_cons_one2 (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem finite_place_apply_le_finite_norm2 (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem finite_norm_cons_one_eq_residue_size_pow (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) = placeNorm2 v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := one_le_finite_norm_cons_one2 v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := exists_finite_place_eq_residue_size_zpow v hyi
  have hN := one_lt_residue_field_size v
  have hkNeg2 : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg hkNeg2]

private theorem finite_set_of_one_lt_finite_place (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v hWitness => ?_
    simp [hx] at hWitness
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hWitness => ne_of_gt hWitness

private theorem exists_integral_scaling_eq_finprod (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => finite_norm_cons_one_eq_residue_size_pow v l
  have hFinite : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => finite_set_of_one_lt_finite_place (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ placeNorm2 v ^ e v := by
    intro v j
    rw [← he v]
    have h := finite_place_apply_le_finite_norm2 v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ hFinite.toFinset := by
    intro v hWitness
    rw [Function.mem_mulSupport] at hWitness
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < finiteNorm2 v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (one_le_finite_norm_cons_one2 v l) (Ne.symm hWitness)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ hFinite.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply is_integral_of_finite_places_le_one
    intro v
    rw [map_mul]
    by_cases hWitness : v ∈ hFinite.toFinset
    · rw [← Finset.mul_prod_erase _ _ hWitness, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := finite_place_abs_norm_mul_residue_size_le_one v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have hAux := finite_place_nat_cast_le_one12 v
        (∏ u ∈ hFinite.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := one_lt_residue_field_size v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ hFinite.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * placeNorm2 v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAux (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * placeNorm2 v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact hWitness ((Set.Finite.mem_toFinset hFinite).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (finite_place_nat_cast_le_one12 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, placeNorm2]

private theorem infinite_norm_cons_one_le_prod (w : InfinitePlace K) (l : Fin n → K) :
    infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infinite_norm_cons_one2 u l)
  have h0 := one_le_infinite_norm_cons_one2 w l
  calc infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ infiniteNorm2 w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem one_le_prod_infinite_norm_cons_one (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (one_le_infinite_norm_cons_one2 u l)

private theorem house_apply_le_prod_infinite_norm_cons_one (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, infiniteNorm2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (infinite_norm_cons_one_le_prod (InfinitePlace.mk φ) l)

theorem integral_form_scaling_bound_finrank : IntegralFormScalingBound fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 hIntegral37 hmP using fun r => exists_integral_scaling_eq_finprod (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + listHeight2 L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + listHeight2 L)) := by
    intro r
    have hQ := one_le_prod_infinite_norm_cons_one (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        infiniteNorm2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [hmP r, relativeLogHeight2, mul_comm]
    have hpos : 0 < relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have hDNe : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have hLogEq : Real.log (relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * formHeight2 (L r) := by
      rw [formHeight2, affineHeight2, hd]; field_simp
    have hh : formHeight2 (L r) ≤ listHeight2 L := le_ciSup (f := fun r => formHeight2 (L r))
      (Set.finite_range _).bddAbove r
    have hle : relativeLogHeight2 (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + listHeight2 L)) := by
      rw [← Real.exp_log hpos, hLogEq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨hIntegral37 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + listHeight2 L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (house_apply_le_prod_infinite_norm_cons_one (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + listHeight2 L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end ArithmeticCore.Roth2.Subspace2
