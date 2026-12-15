/- Reading edition
Combines a generic coefficient-parametrized system with double-exponential tower
arithmetic to verify size, height and tangent hypotheses and derive the final height bound
from an arithmetic model gate.
-/

import P.ExplicitBounds.P.PivotedMinorLocalModels

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore MvPolynomial ArithmeticCore.V ProjectiveEstimates.OrderedLevels ArithmeticCore.V.Vojta

namespace finalHeightReduction

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma evalParams_eq_eval_subst (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x P = eval x (DifferentialSpecialization.RationalExtensions.subst c P) := by
  simp only [DifferentialSpecialization.RationalExtensions.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalParamsAndVars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [evalParamsAndVars]

lemma evalParams_pderiv_eq (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x (pderiv (Sum.inr l) P) = eval x (pderiv l (DifferentialSpecialization.RationalExtensions.subst c
        P)) := by
  simp only [DifferentialSpecialization.RationalExtensions.subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalParamsAndVars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := evalParams_eq_eval_subst c x p
    simp only [DifferentialSpecialization.RationalExtensions.subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [evalParamsAndVars]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [evalParamsAndVars]
      · simp [evalParamsAndVars, h]

lemma support_card_le_pow2 {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) :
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

lemma sum_monomials_coeff_norm_le {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support,
        ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have hFilterNonempty : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := hFilterNonempty
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev SupportIndex := Σ i : Fin r, (ρ i).support

def linearizedEquation (i : Fin r) : MvPolynomial (SupportIndex ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr
      (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def constraintCoeffs (k : SupportIndex ρ) : ℚ := (ρ k.1).coeff k.2

def linearizedSystem : RationalTangentSystem (Fin s) r where
  γ := SupportIndex ρ
  c := constraintCoeffs ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := linearizedEquation ρ

lemma subst_generic_eq_map (i : Fin r) :
    DifferentialSpecialization.RationalExtensions.subst (constraintCoeffs ρ) (linearizedEquation ρ i) =
        map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [linearizedEquation, DifferentialSpecialization.RationalExtensions.subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [constraintCoeffs, Finsupp.prod]

lemma evalParams_generic_eq_aeval (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    evalParamsAndVars (linearizedSystem ρ).c x ((linearizedSystem ρ).ρ i) = aeval x (ρ i) := by
  show evalParamsAndVars (constraintCoeffs ρ) x (linearizedEquation ρ i) = _
  rw [evalParams_eq_eval_subst, subst_generic_eq_map, eval_map, aeval_def, algebraMap_int_eq]

lemma evalParams_pderiv_generic (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    evalParamsAndVars (linearizedSystem ρ).c x (pderiv (Sum.inr l) ((linearizedSystem ρ).ρ i)) = aeval x (pderiv l (ρ i)) :=
        by
  show evalParamsAndVars (constraintCoeffs ρ) x (pderiv (Sum.inr l) (linearizedEquation ρ i)) = _
  rw [evalParams_pderiv_eq, subst_generic_eq_map, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma aeval_jacobian_subst_generic (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (dependentJacobianDet
        fun i => DifferentialSpecialization.RationalExtensions.subst (linearizedSystem ρ).c ((linearizedSystem ρ).ρ i)) =
            aeval x (dependentJacobianDet ρ) := by
  show aeval x (dependentJacobianDet fun i => DifferentialSpecialization.RationalExtensions.subst (constraintCoeffs ρ)
      (linearizedEquation ρ i)) = _
  simp_rw [subst_generic_eq_map]
  have h : dependentJacobianDet (fun i => map (Int.castRingHom ℚ) (ρ i)) =
      map (Int.castRingHom ℚ) (dependentJacobianDet ρ) := by
    unfold dependentJacobianDet
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma X_mul_rename_monomial (k : SupportIndex ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (SupportIndex ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma linearizedEquation_degree_and_coeff_le (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (linearizedEquation ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (linearizedEquation ρ i).support, ((linearizedEquation ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : linearizedEquation ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr)
            (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => X_mul_rename_monomial ρ _ _
    rw [h]
    exact (sum_monomials_coeff_norm_le _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma le_two_pow_two_pow (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma two_pow_two_pow_mono {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma two_pow_two_pow_succ (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma add_le_two_pow_two_pow_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [two_pow_two_pow_succ]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma tower_mul {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [two_pow_two_pow_succ]
  exact Nat.mul_le_mul hx hy

lemma tower_pow {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma tower_sum_le (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := add_le_two_pow_two_pow_succ le_rfl (one L)
  have hSuccTowerPowBound : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := tower_pow hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (le_two_pow_two_pow K).trans (two_pow_two_pow_mono (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := tower_mul hK hSuccTowerPowBound
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (two_pow_two_pow_mono (by omega))
  have hg := (add_le_two_pow_two_pow_succ h1 h2).trans (two_pow_two_pow_mono (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (two_pow_two_pow_mono (by omega))
  have hGrowthEstimate := add_le_two_pow_two_pow_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (le_two_pow_two_pow 2).trans (two_pow_two_pow_mono (by omega))
  exact add_le_two_pow_two_pow_succ hGrowthEstimate htwo

lemma iterate_growth_le_tower (hImported3 : GrowthProperties) (l g Z : ℕ) (hDataZ : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (baseGrowth (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((hImported3 _).2.1 _ g).trans (tower_pow hDataZ ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma level_parameters_le (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ levelExponent3 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : levelExponent3 K k L = 10 ^ 12 * P := by rw [levelExponent3, hP]; ring
  rw [hN]
  norm_num
  omega

lemma exponent_product_le_pow (m E s K g D B : ℕ) (hE : 1 ≤ E) (hgLe3 : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have hLe16 : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLe16 s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have hTwoAddMulLePow : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul hgLe3 (hD.trans hgLe3)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have hExponentLeB : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) hTwoAddMulLePow
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) hExponentLeB

lemma level_arith_bound (K k L : ℕ) (hKLe4 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have hSuccKSqLeBSq : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hKLe4) hSuccKSqLeBSq) hy
  have hLinearLeProduct : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section TangentSpaces
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma totalDegree_map_le {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma ht_intCast_le_log (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : StatementData.ht (n : ℚ) ≤
    Real.log B := by
  rw [StatementData.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    Rat.num_intCast, Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma supportIndex_card_le {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (SupportIndex ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (support_card_le_pow2 _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma height_linearized_le {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, Construction6.Small2 X D (ρ i)) :
    (linearizedSystem ρ).oneAddSumHeights ≤ 1 + Fintype.card (SupportIndex ρ) * (D * Real.log X) := by
  show 1 + ∑ k : SupportIndex ρ, StatementData.ht (constraintCoeffs ρ k) ≤ _
  have h : ∀ k : SupportIndex ρ, StatementData.ht (constraintCoeffs ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := ht_intCast_le_log ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma generic_size_bound {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (linearizedSystem ρ).IsBounded3 (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(supportIndex_card_le ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show Bounded2 _ (0 : MvPolynomial (SupportIndex ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show Bounded2 _ (linearizedEquation ρ i)
    obtain ⟨h1, h2⟩ := linearizedEquation_degree_and_coeff_le ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (support_card_le_pow2 _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma generic_height_conductor (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (hVanish25 : ∀ i, aeval x (ρ i) = 0) (hNotVanish2 : aeval x (dependentJacobianDet ρ) ≠ 0) (htan : TangentKernelBasis ρ x V) :
    (linearizedSystem ρ).FieldInequalityAt x V V where
  ne_zero := hx
  zero i := by rw [evalParams_generic_eq_aeval]; exact hVanish25 i
  evalNeZero := by rw [aeval_jacobian_subst_generic]; exact hNotVanish2
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v hWitness _ => funext fun l => hWitness l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold RationalTangentSystem.isTangentVector
    intro i
    simp only [evalParams_pderiv_generic]
    exact htan.2 a i
  entryDelta a j := htan.1 a j
  tangentRelations a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold RationalTangentSystem.isTangentVector
    intro i
    simp only [evalParams_pderiv_generic]
    exact htan.2 a i

lemma generic_bounded_tangent (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (htan : TangentKernelBasis ρ x V)
    (g : ℕ) : (linearizedSystem ρ).hasBoundedTangentGenerators x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b =>
      b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ =>
      ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end TangentSpaces

end finalHeightReduction

open finalHeightReduction in
theorem tangentHeightBound_holds : finalHeightReduction := by
  intro hImported3 hint hgate K k L m hk hKLe4 s r X ρ x V J hs hr hK hX hρ hNotVanish2 hx htan hJLower hsum hFinalBound
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (baseGrowth (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : tangentSystemHeightRelation (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have hgLe3 : g ≤ G g := by
    have hIdLe : id ≤ baseGrowth (2 ^ (l + 1)) := fun b => by
      show b ≤ baseGrowth _ b
      unfold baseGrowth
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2))
          (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le hIdLe _ g
  have hGLeTower : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact iterate_growth_le_tower hImported3 l g _ (hg ▸ tower_sum_le L K l)
  have hWAddTwoLe : W + 2 ≤ levelExponent3 K k L := by
    subst hl hW
    exact level_parameters_le K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hgLe3 hGLeTower
  have hTowerLeG : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have hOneLeE : 1 ≤ E := Nat.one_le_two_pow.trans (hTowerLeG.trans hgLe3)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ levelExponent3 K k L := by
    have hLe16 : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact tower_mul hGLeTower hGLeTower
    have hKAddThreeLeTower : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (le_two_pow_two_pow _).trans (two_pow_two_pow_mono hKW)
    exact (tower_mul hKAddThreeLeTower hLe16).trans (two_pow_two_pow_mono (by omega))
  have hPowerEstimate := exponent_product_le_pow m E s K g (2 ^ 2 ^ L) _ hOneLeE hgLe3 hTowerLeG (by omega) hB
  have hOneLeTwiceLogX : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hLogXNonneg : 0 ≤ Real.log X := by linarith
  have hPowMulLogXNonneg : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ levelExponent3 K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) hLogXNonneg
  have hJNonneg : 0 ≤ J := hPowMulLogXNonneg.trans hJLower
  have hWittHeightBound : (linearizedSystem ρ).oneAddSumHeights + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := height_linearized_le ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (SupportIndex ρ) : ℝ) ≤ g := by
      exact_mod_cast (supportIndex_card_le ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) hLogXNonneg
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have hScaledHeightLeJ : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((linearizedSystem ρ).oneAddSumHeights + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((linearizedSystem ρ).oneAddSumHeights + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E *
            (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by
        push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ levelExponent3 K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPowerEstimate) hLogXNonneg
      _ ≤ J := hJLower
  have hrel : hasSmallHeightRelation E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (linearizedSystem ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g
        (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (DifferentialSpecialization.RationalExtensions.subst (finalHeightReduction.constraintCoeffs ρ)
            (linearizedEquation ρ i)).totalDegree ≤ _
        rw [subst_generic_eq_map]
        exact (totalDegree_map_le _ _).trans (hD i))
      (by rw [hl]; exact level_arith_bound K k L hKLe4) hl.symm.le le_rfl (hg ▸ generic_size_bound ρ hr hD hK)
      (generic_height_conductor ρ x V hx (fun i => (hρ i).2) hNotVanish2 htan) (generic_bounded_tangent ρ x V htan g)
      (by rw [← hE]; exact hScaledHeightLeJ) hsum hFinalBound
    rw [← hE] at h
    exact h
  obtain ⟨H, hHNonneg, ⟨hWeight, hCoeffBound⟩, hEval⟩ := hint s E m J (fun i => x (.inl i)) hJNonneg hrel
  have hκ : E ≤ 2 ^ 2 ^ levelExponent3 K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, hHNonneg, ⟨hWeight.trans hκ, hCoeffBound⟩, hEval⟩

end ArithBounds.ProjectiveEstimates.LevelBounds
