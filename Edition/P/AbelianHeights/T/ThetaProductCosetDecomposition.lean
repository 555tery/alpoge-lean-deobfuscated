/- Reading edition
Regroups lattice tuples by their total residue modulo mM² to express a product of m theta
series as a finite linear combination of coset sums at period τ/m.
-/

module
public import P.AbelianHeights.T.ThetaSeriesSummability
public import P.AbelianHeights.D.DerivedThetaCharacteristicShifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_prod_and_summable_norm {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, hTail⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 hTail]
      exact (summable_mul_of_summable_norm h0 hTail).hasSum
    have hs := Summable.mul_norm h0 hTail
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have hProdSplit : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have hCompEq : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext hProdSplit
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (hProdSplit p)
    exact ⟨e.hasSum_iff.mp (hCompEq ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def thetaProductResidualExponent {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem prod_theta_term_factorization {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, thetaExpTerm τ (fun j => z j + c i j) (v i) =
      exp (thetaProductResidualExponent τ c fun i j => (v i j : ℂ)) *
        thetaExpTerm ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [thetaExpTerm, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold thetaProductResidualExponent
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem residual_exponent_common_shift {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    thetaProductResidualExponent τ c W = thetaProductResidualExponent τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have hmNe : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold thetaProductResidualExponent
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def shiftedLatticeSum {m M : ℕ} (β : Fin m → ThetaCharacteristic g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def shiftLatticeTuple {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def shiftedTupleVector {m M : ℕ} (β : Fin m → ThetaCharacteristic g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def tupleCharacteristicOffset {m M : ℕ} (β : Fin m → ThetaCharacteristic g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def thetaProductResidualFactor {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → ThetaCharacteristic g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (thetaProductResidualExponent τ (tupleCharacteristicOffset β) fun i j => (shiftedTupleVector β x i j : ℂ))

private theorem sum_shifted_tuple_vector_eq {m M : ℕ} (hM : 0 < M) (β : Fin m → ThetaCharacteristic g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, shiftedTupleVector β x i j = (shiftedLatticeSum β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [shiftedTupleVector, shiftedLatticeSum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem tuple_total_shift {m M : ℕ} (β : Fin m → ThetaCharacteristic g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    shiftedLatticeSum β (shiftLatticeTuple M x k) j = shiftedLatticeSum β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [shiftedLatticeSum, shiftLatticeTuple, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem residual_factor_shift_invariant {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → ThetaCharacteristic g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    thetaProductResidualFactor τ β (shiftLatticeTuple M x k) = thetaProductResidualFactor τ β x := by
  have hMNe : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ tupleCharacteristicOffset β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, tupleCharacteristicOffset]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold thetaProductResidualFactor
  rw [residual_exponent_common_shift hm.ne' τ (tupleCharacteristicOffset β) (fun i j => (shiftedTupleVector β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [shiftedTupleVector, shiftLatticeTuple, Pi.add_apply]
    push_cast
    ring

private def intResidueFin {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem int_cast_residue_fin_eq_emod {N : ℕ} (hN : 0 < N) (x : ℤ) : ((intResidueFin hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem fin_add_mul_emod {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem fin_add_mul_ediv {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def exactFiberProdEquivResidueFiber {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → ThetaCharacteristic g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // shiftedLatticeSum β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => intResidueFin hN (shiftedLatticeSum β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨shiftLatticeTuple M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((intResidueFin hN (shiftedLatticeSum β (shiftLatticeTuple M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [int_cast_residue_fin_eq_emod, tuple_total_shift, congrFun p.1.2 j]
      exact fin_add_mul_emod (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨shiftLatticeTuple M x.1 (fun j => -(shiftedLatticeSum β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => intResidueFin hN (shiftedLatticeSum β x.1 j)) = u := x.2
      rw [tuple_total_shift, ← congrFun hx j, int_cast_residue_fin_eq_emod, Int.emod_def]
      ring⟩,
    fun j => shiftedLatticeSum β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, shiftedLatticeSum β (shiftLatticeTuple M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [tuple_total_shift, congrFun hx j]
      exact fin_add_mul_ediv (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [shiftLatticeTuple, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [shiftLatticeTuple]
    ring)

private theorem siegel_inv_nat_smul {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    sourceSiegel ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hImScale : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [hImScale]
  exact hτ.2.smul (by positivity)

theorem theta_product_coset_decomposition {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (β : Fin m → ThetaCharacteristic g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, weightedThetaSeries2 0 M τ z (β i) =
      ∑ u, l u * weightedCosetThetaSum 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // shiftedLatticeSum β x = fun j => ((u j : ℕ) : ℤ)}, thetaProductResidualFactor τ β x.1, fun z => ?_⟩
  have hLattice := siegel_inv_nat_smul hm hτ
  obtain ⟨hsum, hnorm⟩ := has_sum_prod_and_summable_norm m
    (fun i (n : Fin g → ℤ) => thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (summable_norm_weighted_term 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + tupleCharacteristicOffset β i j)).congr fun n => by simp [multisetMonomial]
  have hsum' : HasSum (fun x => ∏ i, thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j) (shiftedTupleVector β x i))
      (∏ i, ∑' n : Fin g → ℤ, thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have hSummable : Summable fun x =>
      ‖∏ i, thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j) (shiftedTupleVector β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j) (shiftedTupleVector β x i) =
      thetaProductResidualFactor τ β x * thetaExpTerm ((m : ℂ)⁻¹ • τ) z fun j => (shiftedLatticeSum β x j : ℝ) / M := fun x => by
    rw [prod_theta_term_factorization]
    congr 2
    funext j
    exact sum_shifted_tuple_vector_eq hM β x j
  have hL : ∏ i, weightedThetaSeries2 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [weightedThetaSeries2, weightedShiftedThetaSum, multisetMonomial, Multiset.map_zero, Multiset.prod_zero, one_mul,
      tupleCharacteristicOffset]
  rw [hL, (hsum'.tsum_fiberwise fun x j => intResidueFin hN (shiftedLatticeSum β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (exactFiberProdEquivResidueFiber hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖thetaExpTerm ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (summable_norm_weighted_mul 0 (by positivity : 0 < m * M) hLattice (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [multisetMonomial]
  have hExpNe : thetaExpTerm ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // shiftedLatticeSum β x = fun j => ((u j : ℕ) : ℤ)} => ‖thetaProductResidualFactor τ β x.1‖ := by
    refine ((hSummable.comp_injective Subtype.val_injective).div_const
      ‖thetaExpTerm ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (shiftedLatticeSum β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 hExpNe), mul_one]
  unfold weightedCosetThetaSum
  simp only [multisetMonomial, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, thetaExpTerm τ (fun j => z j + tupleCharacteristicOffset β i j) (shiftedTupleVector β (shiftLatticeTuple M p.1.1 p.2) i) = _
  rw [hA, residual_factor_shift_invariant hm hM]
  congr 2
  funext j
  rw [tuple_total_shift, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end ArithmeticCore.AbelianHeights2
