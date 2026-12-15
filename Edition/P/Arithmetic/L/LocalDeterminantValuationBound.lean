/- Reading edition
Establishes order properties under products, factorials and row scaling of determinants,
plus Galois invariance of valuations, then combines them to prove the local determinant
bound.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.N.NormalizedValuationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

namespace LocalDeterminantProof
variable {L : Type} [Field L] [NumberField L] {w : pairConsistencyIndicator L} {q : ℕ}

theorem normalized_valuation_mul2 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : normalizedValue2 w q (y * y') = normalizedValue2 w q y + normalizedValue2 w q y' :=
  (Approximation3.normalized_order_laws L w q hw).2.1 y y' hy hy'

theorem normalized_valuation_div (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : normalizedValue2 w q (y / y') = normalizedValue2 w q y - normalizedValue2 w q y' := by
  rw [eq_sub_iff_add_eq, ← normalized_valuation_mul2 hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem normOrder_anti_of_valuation_le (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    normalizedValue2 w q y' ≤ normalizedValue2 w q y := by
  rw [← sub_nonneg, ← normalized_valuation_div hw hy hy', ← ((Approximation3.normalized_order_laws L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem normalized_valuation_prod (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    normalizedValue2 w q (∏ i ∈ s, y i) = ∑ i ∈ s, normalizedValue2 w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((Approximation3.normalized_order_laws L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, normalized_valuation_mul2 hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem normOrder_factorial_eq_zero (hw : Over w q) {d : ℕ} (hd : d < q) : normalizedValue2 w q (d.factorial : L) = 0 := by
  rw [normalizedValue2, Approximation3.valuation_nat_cast_eq_zero_of_not_dvd hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem det_row_smul {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem coordMap_ne_zero {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : coordinateTransform2 u y ≠ 0 ∧ coordinateDerivative u y ≠ 0 := by
  fin_cases u <;> simp [coordinateTransform2, coordinateDerivative, h.1, sub_ne_zero, h.2.symm]

theorem coordinate_transform_alg_equiv (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : coordinateTransform2 u (γ y) = γ (coordinateTransform2 u y) := by
  fin_cases u <;> simp [coordinateTransform2]

theorem quartic_symmetries {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : RealizesPermutation ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem valuation_pow_aut_eq {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end LocalDeterminantProof
open LocalDeterminantProof

theorem local_determinant_bound_holds : LocalDeterminantInputsImply := by
  classical
  intro hSetup8 smul_eval2 hEigen4 hPick2 hFinalInput2 hFixed2 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he hDetAux4
  choose u hu1 hu2 hu3 using fun a => hFinalInput2 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have hPos13 : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have graded_mem_iff_valuation_bounds := fun a => coordMap_ne_zero (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (unshiftedOrbitIndex π (u a) (A a) k).orbitDerivativeRow ζ x g).det =
      (∏ a, (d.factorial : L) * coordinateDerivative (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (smul_eval2 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact det_row_smul _ _
  have p0 : ∀ a, (d.factorial : L) * coordinateDerivative (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero hPos13 (graded_mem_iff_valuation_bounds a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, hWitness⟩ := hPick2 L w (fun a k => (unshiftedOrbitIndex π (u a) (A a) k).orbitDerivativeRow ζ x g) (hsum ▸ mul_ne_zero P0 hDetAux4)
  set H : Fin s → OrbitIndex d := fun a => unshiftedOrbitIndex π (u a) (A a) (κ a) with hH
  have prodB : ∀ a, (H a).base_proof ζ x ≠ 0 := fun a => hgen.base_ne_zero _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have hrZeroCond : ∀ a, (d.factorial : L) / (H a).base_proof ζ x ≠ 0 := fun a => div_ne_zero hPos13 (prodB a)
  have hRNonneg3 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => hrZeroCond a
  have hJac : jacobian5 ζ x g H = (∏ a, (d.factorial : L) / (H a).base_proof ζ x) * (Matrix.of fun a => (H a).orbitDerivativeRow ζ x g).det :=
    det_row_smul _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, hJac ▸ mul_ne_zero hRNonneg3 hG, ?_⟩
  have h1 := normOrder_anti_of_valuation_le hw (hsum ▸ mul_ne_zero P0 hDetAux4) hG hWitness
  rw [hsum, normalized_valuation_mul2 hw P0 hDetAux4, normalized_valuation_prod hw _ p0] at h1
  rw [hJac, normalized_valuation_mul2 hw hRNonneg3 hG, normalized_valuation_prod hw _ hrZeroCond]
  simp only [fun a => normalized_valuation_mul2 hw hPos13 (graded_mem_iff_valuation_bounds a).2, fun a => normalized_valuation_div hw hPos13 (prodB a), normOrder_factorial_eq_zero hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have relfinrank_bounds_of_orbit_card : ∀ a j, w.valuation L (coordinateTransform2 (u a) (x ((π ^ j) (A a)))) = w.valuation L (coordinateTransform2 (u a) (x (A a))) :=
    fun a j => by rw [quartic_symmetries hact, coordinate_transform_alg_equiv, valuation_pow_aut_eq (hSetup8 L w γ hγ.1)]
  have hZetaLe : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).base_proof ζ x) ≤ w.valuation L (coordinateTransform2 (u a) (x (A a))) := fun a => by
    simp only [hH, OrbitIndex.base_proof, unshiftedOrbitIndex, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, relfinrank_bounds_of_orbit_card]
    exact mul_le_of_le_one_left' (pow_le_one' hZetaLe _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set componentEntropy : Fin s → ℝ := fun a => normalizedValue2 w q ((H a).base_proof ζ x) - normalizedValue2 w q (coordinateTransform2 (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with hStep8
  have s0 : ∀ a, 0 ≤ componentEntropy a := fun a => by
    refine add_nonneg (sub_nonneg.2 (normOrder_anti_of_valuation_le hw (prodB a) (graded_mem_iff_valuation_bounds a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).base_proof ζ x) ≠ 1 → 1 ≤ componentEntropy a := fun a ha => by
    have low := normOrder_anti_of_valuation_le hw (prodB a) (graded_mem_iff_valuation_bounds a).1 (vb a)
    simp only [hStep8]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨norm_charpoly_root_le, hundred_le_lam⟩ := hEigen4 hFixed2 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ normalizedValue2 w q ((H a).base_proof ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at norm_charpoly_root_le
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).base_proof ζ x) := norm_charpoly_root_le
        obtain ⟨n, hn⟩ := hFixed2 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < normalizedValue2 w q ((H a).base_proof ζ x) :=
          low.lt_of_ne fun h => ha (((Approximation3.normalized_order_laws L w q hw).2.2 _ (prodB a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine hundred_le_lam hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (relfinrank_bounds_of_orbit_card a j).trans_le (hu1 a)) (prodB a)
        rw [quartic_symmetries hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : nonunitBaseIndicator ζ x w H ≤ ∑ a, componentEntropy a := by
    rw [nonunitBaseIndicator]
    split_ifs with imported_bound_spec
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 imported_bound_spec
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [hStep8, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end ArithmeticCore.UniformSelection.PolyNorms
