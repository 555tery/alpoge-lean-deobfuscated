/- Reading edition
Combines monomial estimates and local sum bounds to control roots of specialized integer
polynomials at number field places and assemble the constraint reduction.
-/

import Mathlib.RingTheory.Valuation.LocalSubring
import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.S.SpecializedPolynomialRootEstimates

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField ArithmeticCore.Complete2
open ArithmeticCore.UniformSelection.PolyNorms (Small2 SmallUnivariate coeffNatAbsSum5)

namespace ValuationTransferReduction
variable {F μ : Type} [Field F] (v : AbsoluteValue F ℝ) {x : μ → F} {M : ℝ} {e : ℕ}

theorem abs_monomial_le_coeff_mul_pow (hM : 1 ≤ M) (hx : ∀ m, v (x m) ≤ M) {q : MvPolynomial μ ℤ} (hq : q.totalDegree ≤ e) {s : μ →₀ ℕ}
    (hs : s ∈ q.support) : v (algebraMap ℤ F (q.coeff s) * ∏ i ∈ s.support, x i ^ s i) ≤ v (q.coeff s : ℤ) * M ^ e := by
  rw [v.map_mul, v.map_prod, eq_intCast]
  refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ =>
    (v.map_pow _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (hx i) _)).trans ?_) (v.nonneg _)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hM ((le_totalDegree hs).trans hq)

theorem val_sum_le_log_card (hWitness : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun a b ha hb => (hWitness a b).trans (max_le ha hb)) (v.map_zero.trans_le hB) h

theorem abs_leading_mul_abs_root_le [CharZero F] {P : Polynomial (MvPolynomial μ ℤ)} {N : ℕ} {β : F} {κ c : ℝ} (hN : 0 < N)
    (lc : P.leadingCoeff = C (N : ℤ)) (root : P.eval₂ (aeval x).toRingHom β = 0) (hc : ∀ k, v (aeval x (P.coeff k)) ≤ c)
    (hκ : ∀ (f : ℕ → F) (B : ℝ), 0 ≤ B → (∀ i ∈ Finset.range P.natDegree, v (f i) ≤ B) →
      v (∑ i ∈ Finset.range P.natDegree, f i) ≤ κ * B) (hβ : 1 < v β) : v N * v β ≤ κ * c := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, lc, add_eq_zero_iff_eq_neg] at root
  have top : (aeval x).toRingHom (C (N : ℤ)) = (N : F) := by simp
  have key := hκ (fun i => (aeval x).toRingHom (P.coeff i) * β ^ i) (c * v β ^ (P.natDegree - 1))
    (mul_nonneg ((v.nonneg _).trans (hc 0)) (pow_nonneg (v.nonneg _) _)) fun i hi => by
      rw [v.map_mul, v.map_pow]
      exact mul_le_mul (hc i) (pow_le_pow_right₀ hβ.le (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)))
        (pow_nonneg (v.nonneg _) _) ((v.nonneg _).trans (hc 0))
  rw [root, top, v.map_neg, v.map_mul, v.map_pow] at key
  generalize P.natDegree = n at root key
  cases n with
  | zero => simp [hN.ne'] at root
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc, ← mul_assoc] at key
    exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hβ) n)

theorem place_norm_root_le_transfer_bound [NumberField F] (additionLawsExistIff : ProductFormulaProperties) (w : IndexSet F) {P : Polynomial (MvPolynomial μ ℤ)} {N' S : ℕ}
    {N : ℕ+} {β : F} (hN : 0 < N') (lc : P.leadingCoeff = C (N' : ℤ)) (small : SmallUnivariate 2 e P) (he : 0 < e) (hS : 2 * e ≤ S)
    (root : P.eval₂ (aeval x).toRingHom β = 0) (hx : ∀ m, w.norm (x m) ≤ w.bound N) : w.norm β ≤ w.bound (transferCost N S) := by
  have one := fun N => ((additionLawsExistIff F).2.1 w N 1).1
  have hN' : N' ≤ 2 ^ S := (((congrArg coeffNatAbsSum5 lc).trans (IntegralValueBoundReduction.coeff_l1_norm_c_nat_cast N')).ge.trans
    (small.2 P.natDegree).2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have value : ((transferCost N S : ℕ+) : ℕ) = N ^ S * (2 ^ S).factorial ^ S := by
    rw [transferCost, PNat.pow_coe, PNat.mul_coe, mul_pow]
    rfl
  have expand := fun k => (aeval_def x (P.coeff k)).trans (eval₂_eq _ _ _)
  rcases w with w | w
  · refine (le_or_gt (w β) 1).elim (fun h => (pow_le_one₀ (apply_nonneg _ _) h).trans (one _)) fun hβ => ?_
    have hNPos4 : (1 : ℝ) ≤ (N : ℕ) := Nat.one_le_cast.2 N.pos
    have hx' : ∀ m, w.1 (x m) ≤ (N : ℕ) := fun m => by
      have := hx m
      simp only [IndexSet.bound, IndexSet.norm, InfinitePlace.map_natCast] at this
      rw [max_eq_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hNPos4)).trans (one_le_pow₀ hNPos4))] at this
      exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (Nat.cast_nonneg _) InfinitePlace.mult_pos.ne').1 this
    have key := abs_leading_mul_abs_root_le w.1 (κ := e) (c := 2 ^ e * ((N : ℕ) : ℝ) ^ e) hN lc root (fun k => by
      rw [expand]
      refine ((w.1.sum_le _ _).trans (Finset.sum_le_sum fun s hs => (abs_monomial_le_coeff_mul_pow w.1 hNPos4 hx' (small.2 k).1 hs).trans
        (mul_le_mul_of_nonneg_right (IntegralValueBoundReduction.abs_int_cast_le_nat_abs4 w.1 _) (by positivity)))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (small.2 k).2) (by positivity))
      (fun f B hB h => ((w.1.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ B h)).trans (by
        rw [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 small.1) hB)) hβ
    have hFactBound : e * (2 ^ e * (N : ℕ) ^ e) ≤ N ^ S * (2 ^ S).factorial ^ S := by
      rw [← mul_assoc, mul_comm]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right N.pos (by omega)) (le_trans ?_ ((Nat.self_le_factorial _).trans
        (Nat.le_self_pow (by omega) _)))
      exact (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ((pow_add 2 e e).ge.trans
        (Nat.pow_le_pow_right two_pos (by omega)))
    refine le_max_of_le_left (pow_le_pow_left₀ (apply_nonneg _ _) ?_ _)
    rw [InfinitePlace.map_natCast, value]
    refine ((le_mul_of_one_le_left (apply_nonneg _ _) ?_).trans key).trans (by exact_mod_cast hFactBound)
    exact (Nat.one_le_cast.2 hN).trans (InfinitePlace.map_natCast w N').ge
  · refine (le_or_gt (w β) 1).elim (fun h => h.trans (one _)) fun hβ => ?_
    have non : IsNonarchimedean w.1 := FinitePlace.add_le w
    have int : ∀ m : ℤ, w.1 m ≤ 1 := fun _ => non.apply_intCast_le_one (by simp) w.1.map_one w.1.map_neg
    have nat : ∀ m : ℕ, w.1 m ≤ 1 := fun m => by simpa using int m
    have pos : ∀ m : ℕ, 0 < m → 0 < w.1 m := fun m hm => w.1.pos (Nat.cast_ne_zero.2 hm.ne')
    have hNPos4 : 1 ≤ (w.1 (N : ℕ))⁻¹ := (one_le_inv₀ (pos _ N.pos)).2 (nat _)
    have key := abs_leading_mul_abs_root_le w.1 (κ := 1) (c := (w.1 (N : ℕ))⁻¹ ^ e) hN lc root (fun k => by
      rw [expand]
      exact val_sum_le_log_card w.1 non _ _ (by positivity) fun s hs => (abs_monomial_le_coeff_mul_pow w.1 hNPos4
        (fun m => (hx m).trans (max_le ((nat _).trans hNPos4) le_rfl)) (small.2 k).1 hs).trans
        (mul_le_of_le_one_left (by positivity) (int _)))
      (fun f B hB h => (val_sum_le_log_card w.1 non _ f hB h).trans (one_mul B).ge) hβ
    obtain ⟨k, hk⟩ := (Nat.dvd_factorial hN hN').trans (dvd_pow_self _ (by omega : S ≠ 0))
    have hkPos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pow_pos (Nat.factorial_pos _) S)
    refine le_max_of_le_right (show w.1 β ≤ (w.1 ((transferCost N S : ℕ+) : ℕ))⁻¹ from ?_)
    rw [value, hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, w.1.map_mul, w.1.map_mul, w.1.map_pow, mul_inv, ← inv_pow,
      le_mul_inv_iff₀ (mul_pos (pos _ hN) (pos _ hkPos)), ← mul_assoc, mul_comm (w.1 β)]
    exact (mul_le_of_le_one_right (by positivity) (nat k)).trans (key.trans ((one_mul _).trans_le
      (pow_le_pow_right₀ hNPos4 (by omega))))

end ValuationTransferReduction

open ValuationTransferReduction in
theorem assemble_constraint_reduction : ValuationTransferReduction := by
  intro additionLawsExistIff reg hBounds F α β _ _ _ _ 𝒢 a L y b ready card hy hb cover w N hw
  have norm := (additionLawsExistIff F).1 w
  have unit := fun j => (reg F 𝒢 a 2 L).2.2.2.2.1 (b j) ready (hb j)
  obtain ⟨j₁, h₁⟩ := cover ⊤ ⟨fun _ => trivial, fun _ => trivial⟩
  obtain ⟨j₀, -, top⟩ := Finset.univ.exists_max_image (fun j => w.norm (𝒢.z.val (b j))) ⟨j₁, Finset.mem_univ _⟩
  have pos : 0 < w.norm (𝒢.z.val (b j₀)) := lt_of_lt_of_le ((norm _ 0).2.2.1.lt_of_ne' fun h =>
    (unit j₁).1 (fun h₀ => by simp [h₀] at h₁) ((norm _ 0).2.2.2.1.1 h)) (top j₁ (Finset.mem_univ _))
  have ne : b j₀ ≠ 0 := fun h => pos.ne' ((norm _ 0).2.2.2.1.2 (by rw [h, val_zero2]))
  have inv : 𝒢.z.val (b j₀)⁻¹ = (𝒢.z.val (b j₀))⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← mem_and_val_mul _ (hb j₀).1 (unit j₀).2.1, mul_inv_cancel₀ ne, val_one2])
  have a1 : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨j₀⟩
    omega
  have ratio : ∀ j, 𝒢.weightedSimplex 2 (L + 1 + endpointCutWeight a 1) (b j * (b j₀)⁻¹) := fun j => by
    have := (reg F 𝒢 a 2 (L + 1)).2.2.2.1 Bool (fun t => cond t (b j) (b j₀)⁻¹) (monomial (.single true 1 + .single false 1) 1)
      ready.1 (ready.2.1.trans (Nat.le_succ _)) le_rfl (Nat.pow_le_pow_right two_pos a1)
      (Bool.rec (unit j₀).2 (𝒢.weightedSimplex_mono2 one_le_two le_rfl (Nat.le_succ _) (hb j)))
      ⟨(totalDegree_monomial_le _ _).trans (le_trans (by simp [Finsupp.sum_add_index']) (two_le_size3 _)),
        le_trans (by simp [coeffNatAbsSum5, support_monomial]) Nat.one_le_two_pow⟩
    rwa [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ← X, ← X, aeval_X, aeval_X] at this
  have gen : ∀ m, 𝒢.weightedSimplex 2 (L + 1 + endpointCutWeight a 1) (Sum.elim y (fun j => b j * (b j₀)⁻¹) m) :=
    Sum.rec (fun i => 𝒢.weightedSimplex_mono2 one_le_two le_rfl (by omega) (hy i)) ratio
  have integral : IsIntegral (Algebra.adjoin ℚ (Set.range (Sum.elim y fun j => b j * (b j₀)⁻¹))) (b j₀)⁻¹ := by
    set R := Algebra.adjoin ℚ (Set.range (Sum.elim y fun j => b j * (b j₀)⁻¹))
    have mem : (b j₀)⁻¹ ∈ (integralClosure (Subring.closure (R.toSubring : Set 𝒢.K)) 𝒢.K).toSubring := by
      rw [← iInf_valuationSubring_superset]
      refine Subring.mem_iInf.2 fun O => ?_
      obtain ⟨j, hj⟩ := cover O.1 ⟨fun q => O.2 (R.algebraMap_mem q), fun i => O.2 (Algebra.subset_adjoin ⟨.inl i, rfl⟩)⟩
      have := (O.1.valuation_le_one_iff _).2 (O.2 (Algebra.subset_adjoin ⟨.inr j, rfl⟩))
      exact (O.1.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' hj).trans ((map_mul _ _ _).ge.trans this))
    rw [Subring.closure_eq] at mem
    exact mem
  obtain ⟨P, N', hN', lc, small, root⟩ := hBounds a 2 _ 𝒢.s 𝒢.K _ 𝒢.T _ _ 𝒢.basis ready.1 (ready.2.1.trans (by omega)) le_rfl
    (Fintype.card_sum.trans_le card) (fun m => (gen m).2) (𝒢.weightedSimplex_mono2 one_le_two le_rfl (Nat.le_add_right _ _) (unit j₀).2).2
    integral
  have hSizeDouble : 2 * size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 3) ≤ size (L + endpointCutWeight a 4) := by
    have : 2 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := two_mul_endpointCutWeight_le_succ a 3
    have : 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := two_mul_endpointCutWeight_le_succ a 2
    have : 2 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := two_mul_endpointCutWeight_le_succ a 1
    have := endpointCutWeight_pos a 1
    refine (Nat.mul_le_mul_right _ (two_le_size3 (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 3))).trans (le_trans (le_of_eq ?_)
      (size_mono10 (show L + 1 + endpointCutWeight a 1 + endpointCutWeight a 3 + 1 ≤ L + endpointCutWeight a 4 by omega)))
    unfold size
    rw [pow_succ, pow_mul, sq]
  have key := place_norm_root_le_transfer_bound additionLawsExistIff w hN' lc small (size_pos _) hSizeDouble
    (IntegralValueBoundReduction.eval_mem_closure 𝒢.z _ (fun m => (gen m).1) (unit j₀).2.1 P root) (Sum.rec hw fun j => by
      refine le_trans (show w.norm (𝒢.z.val (b j * (b j₀)⁻¹)) ≤ 1 from ?_) ((additionLawsExistIff F).2.1 w N 1).1
      rw [mem_and_val_mul _ (hb j).1 (unit j₀).2.1, inv, (norm _ _).1, (norm _ 0).2.1, mul_inv_le_iff₀ pos, one_mul]
      exact top j (Finset.mem_univ _))
  rw [inv, (norm _ 0).2.1, inv_le_iff_one_le_mul₀ pos] at key
  exact ⟨j₀, ne, key⟩

end ArithmeticCore.V.AtlasAssembly
