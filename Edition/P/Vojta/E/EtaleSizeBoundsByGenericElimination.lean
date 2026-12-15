/- Reading edition
Introduces generic coefficient variables and controls polynomial degrees and coefficient
norms under specialization to derive an étale size bound from regular system elimination.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)

namespace RegularSystemValueReduction

section Norm
variable {σ τ : Type}

theorem coeff_l1_norm_eq_sum_of_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffNatAbsSum5 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold coeffNatAbsSum5
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    coeff_l1_norm_eq_sum_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_l1_norm_eq_sum_of_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coeff_l1_norm_sum_le {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNatAbsSum5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNatAbsSum5]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffNatAbsSum5 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffNatAbsSum5]
  · simp [coeffNatAbsSum5, support_monomial, hc]

theorem coeff_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P * Q) ≤ coeffNatAbsSum5 P * coeffNatAbsSum5 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  unfold coeffNatAbsSum5
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, coeff_l1_norm_monomial, Int.natAbs_mul]

theorem coeff_l1_norm_prod_le {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNatAbsSum5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', coeff_l1_norm_monomial]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeff_l1_norm_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : coeffNatAbsSum5 (P ^ n) ≤ coeffNatAbsSum5 P ^ n := by
  simpa using coeff_l1_norm_prod_le (Finset.range n) fun _ => P

theorem degree_and_norm_le_of_int_subst {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      coeffNatAbsSum5 (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ coeffNatAbsSum5 P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have hfDegree : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have hfNorm : ∀ v, coeffNatAbsSum5 (f v) ≤ B := by
    rintro (k | t)
    · show coeffNatAbsSum5 (C (q k)) ≤ B
      rw [← monomial_zero', coeff_l1_norm_monomial]
      exact hq k
    · show coeffNatAbsSum5 (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, coeff_l1_norm_monomial]
      exact hB
  have hPointwise : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      coeffNatAbsSum5 (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have hIndexWeightEq : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans hIndexWeightEq)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (hfDegree v)
    · refine (coeff_l1_norm_mul_le _ _).trans ?_
      rw [← monomial_zero', coeff_l1_norm_monomial]
      refine Nat.mul_le_mul_left _ ?_
      refine (coeff_l1_norm_prod_le _ _).trans ?_
      calc ∏ v ∈ m.support, coeffNatAbsSum5 (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hfNorm v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB hIndexWeightEq
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (hPointwise m hm).1)
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    rw [coeffNatAbsSum5, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (hPointwise m hm).2

end Norm

section ForGenericSequence
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev ConstraintCoeffIndex := Σ o : κ, (φ o).support

def generic2 (o : κ) : MvPolynomial (ConstraintCoeffIndex φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def constraintCoeffs (k : ConstraintCoeffIndex φ) : ℤ := (φ k.1).coeff k.2

theorem subst_constraint_coeffs_generic (o : κ) :
    subst (fun k => (constraintCoeffs φ k : ℚ)) (generic2 φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [generic2, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [constraintCoeffs, Finsupp.prod]

theorem var_mul_rename_monomial_eq_monomial (k : ConstraintCoeffIndex φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (ConstraintCoeffIndex φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem coeff_l1_norm_sum_monomials_le_card {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    coeffNatAbsSum5 (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  simp [coeff_l1_norm_monomial]

theorem support_card_le_of_degree_sum_le [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hWitness : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hWitness
      · simp [Finsupp.notMem_support_iff.mp hWitness]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem generic_degree_and_norm_le (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (generic2 φ o).totalDegree ≤ D + 1 ∧ coeffNatAbsSum5 (generic2 φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : generic2 φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => var_mul_rename_monomial_eq_monomial φ _ _
    rw [h]
    exact (coeff_l1_norm_sum_monomials_le_card _ _).trans (Finset.card_attach).le

theorem bounded_generic_of_total_degree_le [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : Bounded2 ((D + 1) * 2 ^ (a + 2)) (generic2 φ o) := by
  obtain ⟨h1, h2⟩ := generic_degree_and_norm_le φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change coeffNatAbsSum5 (generic2 φ o) ≤ _
  calc coeffNatAbsSum5 (generic2 φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (support_card_le_of_degree_sum_le _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem map_aeval_int_eq_subst_rat {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end ForGenericSequence

section Growth

theorem le_double_pow_self (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem double_pow_mono {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem double_pow_succ_eq_mul_self (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem add_le_double_pow_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [double_pow_succ_eq_mul_self]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem mul_le_double_pow_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [double_pow_succ_eq_mul_self]
  exact Nat.mul_le_mul hx hy

theorem pow_le_double_pow_add {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem card_weightLevel_sqrt_growth (hGrowthProps : FourPointHypotheses.GrowthIterationProperties) (a L : ℕ) :
    (size L + 1) * (FourPointHypotheses.baseGrowth (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := add_le_double_pow_succ le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (double_pow_mono (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (double_pow_mono (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := mul_le_double_pow_succ hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (double_pow_mono (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := add_le_double_pow_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (le_double_pow_self 2).trans (double_pow_mono (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := add_le_double_pow_succ hsum htwo
  have hExp : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have CanMatch := ((hGrowthProps _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (pow_le_double_pow_add hbase hExp)
  have hSpecAux : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (double_pow_mono (by omega))
  exact (mul_le_double_pow_succ hSpecAux CanMatch).trans (double_pow_mono (by omega))

end Growth

end RegularSystemValueReduction

open RegularSystemValueReduction in
theorem etale_size_bound_of_elimination : RegularSystemValueReduction := by
  classical
  intro hGrowthProps hESpec a X L K ι _ _ _ T ρ h x hι hLimitEq hX hρ hh hLimit
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have hIndexWeightEq : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, coeffNatAbsSum5 (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => bounded_generic_of_total_degree_le φ a (size L) hι o (hIndexWeightEq o)
  have hRegularSystem : IsRegularSystemAt T (fun i => subst (fun k => (constraintCoeffs φ k : ℚ)) (generic2 φ (some i))) x := by
    simp only [subst_constraint_coeffs_generic]
    refine ⟨fun i hi => ?_, fun v hWitness hrel => hLimit.2 v hWitness fun i hi => ?_⟩
    · rw [hcast]
      exact hLimit.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := hESpec (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (ConstraintCoeffIndex φ) ι
    (fun k => (constraintCoeffs φ k : ℚ)) T (fun i => generic2 φ (some i)) (generic2 φ none) x hcard (fun i => hb (some i))
    (hb none) hRegularSystem
  set N := (FourPointHypotheses.baseGrowth (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have hMapEq12 := map_aeval_int_eq_subst_rat (constraintCoeffs φ) P
  have hB : ∀ k, (constraintCoeffs φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hQAux, hQAux6⟩ := degree_and_norm_le_of_int_subst (constraintCoeffs φ) hX1 hB P hPb.1
  have hEvalBound8 := card_weightLevel_sqrt_growth hGrowthProps a L
  rw [← hN] at hEvalBound8
  refine ⟨aeval (Sum.elim (fun k => C (constraintCoeffs φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hQNonneg
    apply hP0
    rw [← hMapEq12, hQNonneg, map_zero]
  · exact hQAux.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hEvalBound8)
  · calc _ ≤ coeffNatAbsSum5 P * (X ^ size L) ^ N := hQAux6
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) hEvalBound8
  · have hh' : aeval x (subst (fun k => (constraintCoeffs φ k : ℚ)) (generic2 φ none)) = aeval x h := by
      rw [subst_constraint_coeffs_generic]
      exact hcast _ _
    rw [hh', ← hMapEq12, hcast] at hPz
    exact hPz

end ArithmeticCore.V.AtlasAssembly
