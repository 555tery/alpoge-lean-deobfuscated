/- Reading edition
Uses uniqueness of bounded base expansions to recover coefficients after Kronecker
substitution and derive degree and algebraic size bounds for monic polynomial factors.
-/

module
public import P.Consequences.R.RelationPolynomialIteratedBounds
public import P.Consequences.R.RootOfBoundedPolynomialSize
public import P.Consequences.A.AlgebraicSizeOfPolynomialRoots
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace RelationPolynomialBounds
open MvPolynomial ArithmeticCore.V.Vojta

theorem base_digits_unique {b : ℕ} : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < b) → (∀ i, g i < b) →
    ∑ i, f i * b ^ (i : ℕ) = ∑ i, g i * b ^ (i : ℕ) → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    have e : ∀ u : Fin (n + 1) → ℕ, ∑ i, u i * b ^ (i : ℕ) = u 0 + b * ∑ i : Fin n, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e f, e g] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have h1 := base_digits_unique (f := fun i => f i.succ) (g := fun i => g i.succ) (fun _ => hf _) (fun _ => hg _) (by
      have := congrArg (· / b) h
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0)] using this)
    funext i
    exact Fin.cases h0 (fun j => congrFun h1 j) i

theorem base_digit_sum_lt_pow {b : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < b) → ∑ i, f i * b ^ (i : ℕ) < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (i : Fin n) _ =>
      show f i.succ * b ^ ((i.succ : Fin (n + 1)) : ℕ) = b * (f i.succ * b ^ (i : ℕ)) by
        rw [Fin.val_succ, pow_succ]; ring, ← Finset.mul_sum]
    have h := base_digit_sum_lt_pow (f := fun i => f i.succ) fun _ => hf _
    have h0 := hf 0
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [pow_succ, mul_comm (b ^ n)]
    simp only [Fin.val_zero, pow_zero, mul_one]
    nlinarith

variable {E σ : Type} [Field E] [Fintype σ] {s : ℕ}

def kroneckerExponent (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) : ℕ := ∑ j, α j * b ^ (e j : ℕ) + k * b ^ s

def kroneckerIdentity (b : ℕ) (e : σ ≃ Fin s) : Polynomial (MvPolynomial σ E) →+* Polynomial E :=
  Polynomial.eval₂RingHom (eval₂Hom Polynomial.C fun j => Polynomial.X ^ b ^ (e j : ℕ)) (Polynomial.X ^ b ^ s)

theorem kronecker_exponent_eq_digit_sum (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) :
    kroneckerExponent b e α k = ∑ i : Fin (s + 1), Fin.lastCases k (fun i => α (e.symm i)) i * b ^ (i : ℕ) := by
  rw [Fin.sum_univ_castSucc, kroneckerExponent, Fin.lastCases_last, Fin.val_last]
  simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
  congr 1
  rw [← e.sum_comp]
  simp

theorem kronecker_exponent_injective {b : ℕ} (e : σ ≃ Fin s) {α β : σ →₀ ℕ} {k l : ℕ} (hα : ∀ j, α j < b) (hβ : ∀ j, β j < b)
    (hk : k < b) (hl : l < b) (h : kroneckerExponent b e α k = kroneckerExponent b e β l) : α = β ∧ k = l := by
  rw [kronecker_exponent_eq_digit_sum, kronecker_exponent_eq_digit_sum] at h
  have hd := base_digits_unique (b := b) (f := fun i : Fin (s + 1) => Fin.lastCases k (fun i => α (e.symm i)) i)
    (g := fun i : Fin (s + 1) => Fin.lastCases l (fun i => β (e.symm i)) i)
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk, hα])
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hl, hβ]) h
  refine ⟨Finsupp.ext fun j => ?_, by simpa using congrFun hd (Fin.last s)⟩
  simpa using congrFun hd (e j).castSucc

theorem kronecker_exponent_lt_next_block {b : ℕ} (e : σ ≃ Fin s) {α : σ →₀ ℕ} (k : ℕ) (hα : ∀ j, α j < b) :
    kroneckerExponent b e α k < (k + 1) * b ^ s := by
  have h : ∑ j, α j * b ^ (e j : ℕ) < b ^ s := by
    rw [← e.symm.sum_comp]
    simpa using base_digit_sum_lt_pow (f := fun i => α (e.symm i)) fun i => hα _
  rw [kroneckerExponent, add_mul, one_mul]
  omega

theorem kronecker_eq_sum (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) :
    kroneckerIdentity b e F = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      Polynomial.C ((F.coeff k).coeff α) * Polynomial.X ^ kroneckerExponent b e α k := by
  rw [kroneckerIdentity, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, kroneckerExponent, pow_add]
  congr 1
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact mul_comm _ _

theorem kronecker_coeff_eq_sum (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) (n : ℕ) :
    (kroneckerIdentity b e F).coeff n = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      if n = kroneckerExponent b e α k then (F.coeff k).coeff α else 0 := by
  simp only [kronecker_eq_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

def FitsKroneckerBase (b : ℕ) (F : Polynomial (MvPolynomial σ E)) : Prop :=
  F.natDegree < b ∧ ∀ k, ∀ α ∈ (F.coeff k).support, ∀ j, α j < b

theorem kronecker_coeff_at_exponent {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : FitsKroneckerBase b F)
    {k : ℕ} {α : σ →₀ ℕ} (h : (F.coeff k).coeff α ≠ 0) :
    (kroneckerIdentity b e F).coeff (kroneckerExponent b e α k) = (F.coeff k).coeff α := by
  classical
  have hk : k ∈ F.support := Polynomial.mem_support_iff.2 fun h' => h (by simp [h'])
  have hα : α ∈ (F.coeff k).support := mem_support_iff.2 h
  have hlt : ∀ k' ∈ F.support, k' < b := fun k' hk' => (Polynomial.le_natDegree_of_mem_supp k' hk').trans_lt hF.1
  rw [kronecker_coeff_eq_sum, Finset.sum_eq_single_of_mem k hk, Finset.sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · intro β hβ hNonzero
    exact ite_eq_right fun h' => hNonzero (kronecker_exponent_injective e (hF.2 k α hα) (hF.2 k β hβ) (hlt k hk) (hlt k hk) h').1.symm
  · intro k' hk' hNonzero
    refine Finset.sum_eq_zero fun β hβ => ite_eq_right fun h' => hNonzero ?_
    exact (kronecker_exponent_injective e (hF.2 k α hα) (hF.2 k' β hβ) (hlt k hk) (hlt k' hk') h').2.symm

omit [Fintype σ] in
theorem kronecker_coeff_zero_or_original {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : FitsKroneckerBase b F)
    (n : ℕ) :
    (kroneckerIdentity b e F).coeff n = 0 ∨ ∃ k α, (kroneckerIdentity b e F).coeff n = (F.coeff k).coeff α := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  by_cases h : ∃ k ∈ F.support, ∃ α ∈ (F.coeff k).support, n = kroneckerExponent b e α k
  · obtain ⟨k, -, α, hα, rfl⟩ := h
    exact Or.inr ⟨k, α, kronecker_coeff_at_exponent e hF (mem_support_iff.1 hα)⟩
  · push Not at h
    refine Or.inl ?_
    rw [kronecker_coeff_eq_sum]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα => ite_eq_right (h k hk α hα)

omit [Fintype σ] in
theorem kronecker_monic_and_natDegree {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : F.Monic)
    (hb : FitsKroneckerBase b F) : (kroneckerIdentity b e F).Monic ∧ (kroneckerIdentity b e F).natDegree = F.natDegree * b ^ s := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  have h0 : kroneckerExponent b e 0 F.natDegree = F.natDegree * b ^ s := by simp [kroneckerExponent]
  have h1 : (F.coeff F.natDegree).coeff 0 ≠ 0 := by simp [hF.coeff_natDegree]
  have htop : (kroneckerIdentity b e F).coeff (F.natDegree * b ^ s) = 1 := by
    rw [← h0, kronecker_coeff_at_exponent e hb h1, hF.coeff_natDegree, AddMonoidAlgebra.coeff_one_zero]
  have hle : ∀ k ∈ F.support, ∀ α ∈ (F.coeff k).support, kroneckerExponent b e α k ≤ F.natDegree * b ^ s := by
    intro k hk α hα
    rcases (Polynomial.le_natDegree_of_mem_supp k hk).lt_or_eq with projHeight_factorial | rfl
    · exact (kronecker_exponent_lt_next_block e k (hb.2 k α hα)).le.trans (Nat.mul_le_mul_right _ projHeight_factorial)
    · rw [hF.coeff_natDegree, ← C_1, support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      rw [hα, h0]
  have hdeg : (kroneckerIdentity b e F).natDegree = F.natDegree * b ^ s := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [kronecker_coeff_eq_sum]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα =>
      ite_eq_right (by have := hle k hk α hα; omega)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

omit [Fintype σ] in
theorem totalDegree_option_equiv_symm_le {F : Polynomial (MvPolynomial σ E)} {D : ℕ}
    (h : ∀ k ∈ F.support, k + (F.coeff k).totalDegree ≤ D) :
    ((optionEquivLeft E σ).symm F).totalDegree ≤ D := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have e1 : (optionEquivLeft E σ).symm (Polynomial.C (F.coeff k)) = rename some (F.coeff k) := by
    simp [optionEquivLeft]
  rw [e1, optionEquivLeft_symm_X, totalDegree_X_pow]
  have := totalDegree_rename_le some (F.coeff k)
  have := h k hk
  omega

theorem alg_of_size_of_le {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, BoundedSpecialisation.bounded_mono91 h hb, hH⟩

theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 0 :=
  ⟨X none, X_ne_zero _, BoundedSpecialisation.bounded_mono91 hg (BoundedSpecialisation.bounded_X _), by simp⟩

theorem bounded_esymm (N j : ℕ) : Bounded2 (N + 2 ^ N) (esymm (Fin N) ℤ j) := by
  have h := AlgebraicRootSizeReduction.bounded_sum5 (g := N) (Finset.powersetCard j (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t _ =>
      BoundedSpecialisation.bounded_mono91 (by simpa using t.card_le_univ)
        (BoundedSpecialisation.bounded_finset_prod t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ =>
            BoundedSpecialisation.bounded_X i)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact BoundedSpecialisation.bounded_mono91 (by have := Nat.choose_le_two_pow N j; omega) h

theorem monic_factor_degree_and_coeff_size {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) (hG' : Good G) (B :
    IndependentParameterField) {E σ : Type} [Field E] [IsAlgClosed E]
    [Algebra E B.K] [Fintype σ] {m : ℕ} {P Q : Polynomial (MvPolynomial σ E)} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P ∣ Q) (hτ : Fintype.card B.τ ≤ m) (hσ : Fintype.card σ ≤ m) (hQAux : Q.natDegree ≤ m)
    (hDenPos : ∀ k, (Q.coeff k).totalDegree ≤ m)
    (hQs : ∀ k α, AlgOfSize2 m B.y (algebraMap E B.K ((Q.coeff k).coeff α))) :
    P.natDegree ≤ m ∧ (∀ k, (P.coeff k).totalDegree ≤ 2 * m) ∧
      ∀ k α, AlgOfSize2 (coefficientGrowthBound G m) B.y (algebraMap E B.K ((P.coeff k).coeff α)) := by
  classical
  have hQNonneg : Q ≠ 0 := hQ.ne_zero
  have hNatDegEq : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPQ hQNonneg).trans hQAux
  have hPc : ∀ k, (P.coeff k).totalDegree ≤ 2 * m := by
    have hQLe2 : ((optionEquivLeft E σ).symm Q).totalDegree ≤ 2 * m :=
      totalDegree_option_equiv_symm_le fun k hk => by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have := hDenPos k
        omega
    have hle := totalDegree_le_of_dvd_of_isDomain (map_dvd (optionEquivLeft E σ).symm hPQ)
      ((map_ne_zero_iff _ (optionEquivLeft E σ).symm.injective).2 hQNonneg)
    intro k
    have := totalDegree_coeff_optionEquivLeft_le E σ ((optionEquivLeft E σ).symm P) k
    rw [AlgEquiv.apply_symm_apply] at this
    omega
  refine ⟨hNatDegEq, hPc, fun k α => ?_⟩
  set m' := (2 * m + 1) ^ (m + 1) with hm'
  have hShift17 : 2 * m + 1 ≤ m' := Nat.le_self_pow (by omega) _
  have hbData : FitsKroneckerBase (2 * m + 1) P := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hPc k; omega)⟩
  have hqAux5 : FitsKroneckerBase (2 * m + 1) Q := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hDenPos k; omega)⟩
  set e := Fintype.equivFin σ
  obtain ⟨hPm, hPrimePowLe⟩ := kronecker_monic_and_natDegree e hP hbData
  obtain ⟨hQ2, hQAux6⟩ := kronecker_monic_and_natDegree e hQ hqAux5
  have hPowBound8 : ∀ d ≤ m, d * (2 * m + 1) ^ Fintype.card σ ≤ m' := fun d hd =>
    (Nat.mul_le_mul (hd.trans (by omega : m ≤ 2 * m + 1)) (Nat.pow_le_pow_right (by omega) hσ)).trans
      (le_of_eq (pow_succ' _ _).symm)
  have hPN : (kroneckerIdentity (2 * m + 1) e P).natDegree ≤ m' := hPrimePowLe ▸ hPowBound8 _ hNatDegEq
  have hNUpper : (kroneckerIdentity (2 * m + 1) e Q).natDegree ≤ m' := hQAux6 ▸ hPowBound8 _ hQAux
  have hfb : 1 ≤ coefficientGrowthBound G m := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hG'.lowerTail _))
  by_cases h0 : (P.coeff k).coeff α = 0
  · rw [h0, map_zero]
    exact alg_of_size_zero _ hfb
  have hRoot5 : ∀ ρ ∈ (kroneckerIdentity (2 * m + 1) e P).roots,
      AlgOfSize2 (G (2 * m' + 2)) B.y (algebraMap E B.K ρ) := by
    intro ρ hρ
    refine alg_of_size_root_of_coeff_bounds hG.2.2.2.2.2.2.2.2.1 B (R := (kroneckerIdentity (2 * m + 1) e Q).map (algebraMap E B.K))
      (hQ2.map _).ne_zero (Polynomial.natDegree_map_le.trans hNUpper) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]
      rcases kronecker_coeff_zero_or_original e hqAux5 i with h | ⟨k', α', h⟩
      · rw [h, map_zero]
        exact alg_of_size_zero _ (by omega)
      · rw [h]
        exact alg_of_size_of_le (by omega) (hQs k' α')
    · have := ((Polynomial.mem_roots'.1 hρ).2.dvd (map_dvd (kroneckerIdentity (2 * m + 1) e) hPQ)).eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]
  have hn : kroneckerExponent (2 * m + 1) e α k ≤ (kroneckerIdentity (2 * m + 1) e P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [kronecker_coeff_at_exponent e hbData h0]; exact h0)
  rw [← kronecker_coeff_at_exponent e hbData h0,
    Polynomial.coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hn, hPm.leadingCoeff, one_mul]
  set j := (kroneckerIdentity (2 * m + 1) e P).natDegree - kroneckerExponent (2 * m + 1) e α k
  set l := (kroneckerIdentity (2 * m + 1) e P).roots.toList with hl
  have hlen : l.length ≤ m' := by rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; exact hPN
  let f : Fin l.length → B.K := fun i => algebraMap E B.K (l.get i)
  have hf : ∀ i, AlgOfSize2 (G (2 * m' + 2) + m') B.y (f i) := fun i =>
    alg_of_size_of_le (by omega) (hRoot5 _ (Multiset.mem_toList.1 (List.get_mem l i)))
  have hx : aeval f (C ((-1) ^ j) * esymm (Fin l.length) ℤ j) =
      algebraMap E B.K ((-1) ^ j * (kroneckerIdentity (2 * m + 1) e P).roots.esymm j) := by
    have hfl : f = algebraMap E B.K ∘ l.get := rfl
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [hfl, MvPolynomial.aeval_algebraMap_apply, aeval_esymm_eq_multiset_esymm, Fin.univ_val_map,
      List.ofFn_get, hl, Multiset.coe_toList]
  have h2 : 2 ^ l.length ≤ G (2 * m' + 2) :=
    ((Nat.pow_le_pow_right (by norm_num) (by omega : l.length ≤ 2 * m' + 2 + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)).trans (hG'.2 _)
  refine (hG.2.1 B _ (Fin l.length)).1 f _ hf ⟨C ((-1) ^ j) * esymm (Fin l.length) ℤ j, 1, ?_, ?_, by simp, ?_⟩
  · have hr : G (2 * m' + 2) = G (2 * (2 * m + 1) ^ (m + 1) + 2) := rfl
    exact BoundedSpecialisation.bounded_mono91 (by omega)
      (AlgebraicRootSizeReduction.bounded_mul46 (BoundedSpecialisation.bounded_C (g := 0) _ (by simp)) (bounded_esymm l.length j))
  · simpa using BoundedSpecialisation.bounded_C (σ := Fin l.length) (g := G (2 * m' + 2) + m') 1
      (by simpa using Nat.one_le_two_pow)
  · rw [map_one, one_mul, hx]

end RelationPolynomialBounds
end ArithmeticResults.LogCotangent2
