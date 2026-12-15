/- Reading edition
Controls integer linear combinations and shifted sums of products in a rational germ, then
combines these bounds with matrix evaluation identities for lifting.
-/

module

public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

private theorem val_coe {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [ArithmeticCore.V.RationalPoint2.val]

private theorem map_val_subtype_eq_map_phi {K F α β : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact val_coe z (P i k)

private theorem map_val_mul {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : ArithmeticCore.V.RationalPoint2 K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, map_val_subtype_eq_map_phi, map_val_subtype_eq_map_phi, map_val_subtype_eq_map_phi, Matrix.map_mul]

private theorem val_det5 {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : ArithmeticCore.V.RationalPoint2 K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, map_val_subtype_eq_map_phi]
  exact (val_coe z _).trans (RingHom.map_det _ _)

private theorem val_int_cast2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := val_coe z (c : z.A)
  rw [map_intCast] at h
  simpa using h

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) :
    z.val (0 : K) = 0 := by
  simpa using val_int_cast2 z 0

private theorem val_add_int_cast_of_mem {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := val_coe z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← val_coe z ⟨x, hx⟩] at h
  simpa using h

private theorem coeff_l1_norm_add_le4 {σ : Type} (P R : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (P + R) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 R := by
  classical
  unfold coeffNatAbsSum5
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]

private theorem coeff_l1_norm_sum_le4 {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∑ t ∈ s, P t) ≤ ∑ t ∈ s, coeffNatAbsSum5 (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [coeffNatAbsSum5]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (coeff_l1_norm_add_le4 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffL1Norm_monomial_le {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    coeffNatAbsSum5 (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold coeffNatAbsSum5
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]

private theorem coeffL1Norm_C_mul_X_le {σ : Type} (i : σ) (c : ℤ) :
    coeffNatAbsSum5 (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact coeffL1Norm_monomial_le _ _

private theorem coeff_l1_norm_var_mul_var {σ : Type} (i k : σ) :
    coeffNatAbsSum5 (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact coeffL1Norm_monomial_le _ _

private theorem coeffL1Norm_C_le {σ : Type} (c : ℤ) :
    coeffNatAbsSum5 (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact coeffL1Norm_monomial_le _ _

private theorem size_mono2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem two_pow_le_pow_size {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)

private theorem two_le_size2 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)

private theorem locallyRealizable_mono4 (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.Admissible4 a X L k) (hL : a ≤ L')
    (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) : 𝒢.Admissible4 a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (size_mono2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (size_mono2 hle))⟩⟩

private theorem lift_weight_sum_le_fifth_weight (a : ℕ) : endpointCutWeight a 3 + endpointCutWeight a 1 + endpointCutWeight a 2 + endpointCutWeight a 1 ≤ endpointCutWeight a 5 := by
  unfold endpointCutWeight
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith

private theorem endpointCutWeight_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by positivity) h

private theorem weightedSimplex_mono (hGerm10 : GermBasicProperties) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.weightedSimplex X L f) : 𝒢.weightedSimplex X L' f :=
  (hGerm10 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h

private theorem weighted_simplex_int_linear_comb (hGerm10 : GermBasicProperties) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (haLeL2 : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.weightedSimplex X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : Small2 X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (two_le_size2 L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (coeff_l1_norm_sum_le4 _ _).trans ((Finset.sum_le_sum fun i _ => coeffL1Norm_C_mul_X_le i (c i)).trans
        (hc.trans (two_pow_le_pow_size le_rfl hX)))
  have h := (hGerm10 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs haLeL2 hX hcard hy hS
  simpa [mul_comm] using h

private theorem weighted_simplex_sum_mul_add_int (hGerm10 : GermBasicProperties) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (haLeL2 : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.weightedSimplex X L (y k)) (hz : ∀ k, 𝒢.weightedSimplex X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 1) (∑ k, y k * z k + c) := by
  have hS : Small2 X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (two_le_size2 L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (coeff_l1_norm_add_le4 _ _).trans (le_trans ?_ (hc.trans (two_pow_le_pow_size le_rfl hX)))
      refine Nat.add_le_add ((coeff_l1_norm_sum_le4 _ _).trans ?_) (coeffL1Norm_C_le c)
      refine (Finset.sum_le_sum fun k _ => coeff_l1_norm_var_mul_var _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.weightedSimplex X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (hGerm10 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs haLeL2 hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h

theorem assemble_germ_lift_step : BoundedReconstructionAssembly := by
  intro hGerm10 hHoms hConstruction6 hKernel4 𝒢 a X L j h κ ν _ _ v Ψ hRInput ha hj hGridBoundary hΨ hH
  obtain ⟨m, B, hIndepB4, hSpanEq17, hB8⟩ := hH
  have hPowBound8 : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [hPowBound8.1, hPowBound8.2]
  have haAux6 : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := hRInput.1
  have haLeL2 : a ≤ L := hRInput.2.1
  have hX : 2 ≤ X := hRInput.2.2.1
  have hLogBound5 := lift_weight_sum_le_fifth_weight a
  have hRFour : 𝒢.Admissible4 a X L 4 :=
    locallyRealizable_mono4 𝒢 hRInput haLeL2 (Nat.add_le_add_left (endpointCutWeight_mono a (by norm_num)) L)
  have hRAux3 : 𝒢.Admissible4 a X (L + endpointCutWeight a 3 + endpointCutWeight a 1) 2 := locallyRealizable_mono4 𝒢 hRInput (by omega) (by omega)
  obtain ⟨hRSimplex2, m', ℓ, hlen, hKernelSpan, hli, hSpan⟩ := hKernel4 𝒢 a X L j κ ν v Ψ hRFour hna hj hGridBoundary hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card hIndepB4
    rw [hSpan] at e1
    rw [hSpanEq17] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using hIndepB4.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => iteratedDeriv2 v (ℓ i) (Ψ l) with hRDef
  have hRSimplex : ∀ i l, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (R i l) := fun i l => hRSimplex2 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (hRSimplex i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, hSpanEq17, ← hSpan]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have hDetT : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hCLogT⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, hCLogT, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hRDef]
  obtain ⟨𝒬, hQSpec19, relation3, hw⟩ := hConstruction6 ν m' B hIndepB4
  have hCongr2 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.weightedSimplex X (L + endpointCutWeight a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, hQBound21, -⟩ := relation3 Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + endpointCutWeight a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + endpointCutWeight a 3) := Nat.pow_le_pow_right two_pos (by linarith [hPowBound8.1, hPowBound8.2])
    have hEntries : ∀ i k, 𝒢.weightedSimplex X (L + endpointCutWeight a 3 + endpointCutWeight a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := weighted_simplex_int_linear_comb hGerm10 𝒢 (R i) (fun l => Q l k) hs (by omega) hX hCongr2
          (fun l => hRSimplex i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, hWeighted7, hMatrixSpec3⟩ :=
      (hHoms ℚ 𝒢 a X _ hRAux3).2.1 (Fin m') _ (by simpa using hmn.trans hna) hEntries
    have hAddBound2 : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (hEntries i k).1
    have hDetMap : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [map_val_mul 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [val_int_cast2]
    have hDetUnit17 : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := val_det5 𝒢.z _ hAddBound2
      rw [h0, val_zero2, hDetMap, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero hDetT hQBound21 h1.symm
    have hMapIdentity2 : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [map_val_mul _ _ _ (fun i k => (hWeighted7 i k).1) hRA, hMatrixSpec3, hDetMap, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hDetT)]
    refine ⟨hDetUnit17, fun i l => ⟨?_, congrFun (congrFun hMapIdentity2 i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hWeighted7 i k).1 (hRA k l)
    · have hExpFactor : card (Fin m') + c.natAbs ≤ 2 ^ (L + endpointCutWeight a 3 + endpointCutWeight a 1 + endpointCutWeight a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + endpointCutWeight a 3 + endpointCutWeight a 1 + endpointCutWeight a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := weighted_simplex_sum_mul_add_int hGerm10 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [hPowBound8.1, hPowBound8.2]) (fun k => hWeighted7 i k)
        (fun k => weightedSimplex_mono hGerm10 𝒢 (by omega) (by omega) (hRSimplex k l)) hExpFactor
      rw [Matrix.mul_apply]
      exact weightedSimplex_mono hGerm10 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have hValEq5 : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, hSpec76⟩ := key t.1.1 t.1.2
    rw [val_add_int_cast_of_mem _ (hSpec76 _ _).1, (hSpec76 _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have hDet3 : 0 ≤ maximalMinorLogHeight B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul hQSpec19 (Nat.mul_le_mul_right _ hmn)
    nlinarith [hPowBound8.1, hPowBound8.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, hValEq5]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, hValEq5]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [hDet3.trans hB8]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((relation3 t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, hPowNonnegQ, hQWitness3⟩ := hw w
    obtain ⟨hDetUnit17, hSpec76⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, hQWitness3⟩
    · rw [← hKernelSpan, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (iteratedDeriv2 v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hRDef]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ hDetUnit17]
    · rw [← hSpanEq17, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (hSpec76 i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, hValEq5]
      split_ifs with he
      · cases w <;> simp [placeNorm]
      · exact hPowNonnegQ i l

end ArithmeticCore.V.AtlasAssembly
