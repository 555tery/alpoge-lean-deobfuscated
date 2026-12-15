/- Reading edition
Bounds polynomial products, derivatives and evaluation in an extra variable, then combines
derivation and box estimates to bound logarithmic Jacobians by four growth iterations.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.B.BoundedModelFromDifferentialData
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Arithmetic.R.RecursiveImplicitWittExpansion

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial Module ArithmeticCore.V.Derivations2
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_mul_le coeff_l1_norm_prod_le coeff_l1_norm_sum_le coeff_l1_norm_monomial coeff_l1_norm_one)
open Fintype (card)

namespace FieldModelConstructionStatement

theorem le_growth_of_le_four_mul_add_four {G : ℕ → ℕ} (hG : Good G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem mul_le_growth_of_le {G : ℕ → ℕ} (hG : Good G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem iterate_le_iterate_of_le16 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_growth_of_le_four_mul_add_four hG (by omega))

theorem linear_bound_le_next_iterate {G : ℕ → ℕ} (hG : Good G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_four_mul_add_four hG h

theorem mul_le_next_iterate3 {G : ℕ → ℕ} (hG : Good G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact mul_le_growth_of_le hG ha hc

theorem bounded_mono71 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono71 h hb, he⟩

theorem bounded_one {σ : Type} (k : ℕ) : Bounded2 k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [coeff_l1_norm_one]
  exact Nat.one_le_two_pow

theorem bounded_zero {σ : Type} (k : ℕ) : Bounded2 k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem bounded_mul20 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_prod9 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (coeff_l1_norm_prod_le s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem coeff_l1_norm_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (pderiv i P) ≤ P.totalDegree * coeffNatAbsSum5 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  rw [show coeffNatAbsSum5 P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((ArithmeticCore.UniformSelection.PolyNorms.exponent_le_sum m i).trans (le_totalDegree hm))

theorem bounded_pderiv {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 k P) (i : σ) :
    Bounded2 (2 * k) (pderiv i P) := by
  refine ⟨(ArithmeticCore.UniformSelection.AuxVar.WittRootCoefficientRepresentation.totalDegree_pderiv_le13 i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (coeff_l1_norm_pderiv_le i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem coeff_l1_norm_rename_le3 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (rename f P) ≤ coeffNatAbsSum5 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coeff_l1_norm_monomial]


theorem univariateCoefficientBound_mono5 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : UnivariateCoefficientBound a p) :
    UnivariateCoefficientBound b p :=
  ⟨hp.1.trans h, fun k => bounded_mono71 h (hp.2 k)⟩

theorem eval_coeff_poly_eq_aeval_sum {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    evalCoeffPoly c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, eval_pair_eq_aeval_sum_elim]
  rfl

theorem bounded_sum_coeff_mul_extra_var_pow {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, Bounded2 b (a.coeff k)) :
    Bounded2 (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (coeff_l1_norm_sum_le _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, coeffNatAbsSum5 (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (coeff_l1_norm_mul_le _ _).trans (by
          rw [X_pow_eq_monomial, coeff_l1_norm_monomial, Int.natAbs_one, mul_one]
          exact (coeff_l1_norm_rename_le3 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem bounded_derivative_coeff2 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : UnivariateCoefficientBound b W)
    (k : ℕ) : Bounded2 (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact bounded_zero _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : Bounded2 b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show coeffNatAbsSum5 (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, coeff_l1_norm_monomial, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact bounded_mul20 (hW.2 (k + 1)) hQ

theorem sized_mono {g g' : ℕ} {X : DerivationFrame} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized2 g X y c w) : Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => alg_of_size_mono2 h (hS.size.1 j),
    fun l => alg_of_size_mono2 h (hS.size.2.1 l), fun i => alg_of_size_mono2 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem algOfSize_aeval4 (additionLawsExistIff : Size2.BoxEstimates G) (E : IndependentParameterField) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, AlgOfSize2 k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 k P) : AlgOfSize2 (G k) E.y (aeval w P) :=
  (additionLawsExistIff.2.1 E k ι).1 w _ hw ⟨P, 1, hP, bounded_one k, by simp, by simp⟩

theorem alg_of_size_log_jacobian4 (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (deriv : parameterComplexityStatement G) {g : ℕ} {X : DerivationFrame} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, AlgOfSize2 g y (u i)) :
    AlgOfSize2 (G^[4] g) y (logJacobianDet X.D u) := by
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := le_growth_of_le_four_mul_add_four hG (by omega)
  have hSizeNonneg2 : AlgOfSize2 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) y (m : X.K) := fun m hm =>
    (additionLawsExistIff.1 E g _ _ hSizeNonneg2 hSizeNonneg2).2.2.2.2.2 m hm
  have h0 : AlgOfSize2 (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : AlgOfSize2 (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, AlgOfSize2 (G g) y x → AlgOfSize2 (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (sized_mono hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := le_growth_of_le_four_mul_add_four hG (by omega)
  have hentry : ∀ a i, AlgOfSize2 (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (additionLawsExistIff.1 E _ _ _ (hD a _ (alg_of_size_mono2 hg (hu i)))
      (alg_of_size_mono2 hgg (additionLawsExistIff.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := le_growth_of_le_four_mul_add_four hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (additionLawsExistIff.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end FieldModelConstructionStatement

open FieldModelConstructionStatement in
theorem model_construction_of_field_estimates : FieldModelConstructionStatement := by
  intro free cover identities tree G G' hL additionLawsExistIff deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hXi5 hξ
  classical
  have hG := hL.1
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => iterate_le_iterate_of_le16 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → AlgOfSize2 (G^[i] g) y x → AlgOfSize2 (G^[j] g) y x :=
    fun h hx => alg_of_size_mono2 (lv _ _ h) hx
  have hUpZero : ∀ {j : ℕ} {x : X.K}, AlgOfSize2 g y x → AlgOfSize2 (G^[j] g) y x :=
    fun hx => alg_of_size_mono2 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have hGammaStep : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hEntryBound, hRoot5, hT, hη, hrk, hStep17, hSpecializes⟩ := tree X hs B ξ hξ
  have hEtaLe4 : ∀ β i, AlgOfSize2 g y (η β i) := fun β i => by
    rcases hEntryBound β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact hXi5 β' i'
  have hSizeNonneg2 : AlgOfSize2 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hBase4 : AlgOfSize2 (G^[1] g) y (1 : X.K) := by
    simpa using (additionLawsExistIff.1 E g _ _ hSizeNonneg2 hSizeNonneg2).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, hVarthetaSize, hFrame, hWAux, hW, hW', hMin2, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded2 (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      AlgOfSize2 (G^[3] g) y n ∧ AlgOfSize2 (G^[3] g) y m ∧ (β ≠ root →
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      logJacobianDet X.D (η (par β)) * η (par β) (pos β) * n = -(logJacobianDet X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, bounded_zero _, one_ne_zero, one_ne_zero, up (by norm_num) hBase4, up (by norm_num) hBase4,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨hEtaLe4 β i, hEtaLe4 (par β) i⟩) (hη β).1 (hη (par β)).1 (hStep17 β h).2
      have hVal2 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded2 (G^[2] g) Q → AlgOfSize2 (G^[3] g) y
          (evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [eval_pair_eq_aeval_sum_elim]
        refine algOfSize_aeval4 additionLawsExistIff E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact hUpZero (j := 2) (hS.size.1 j)
        · exact hUpZero (j := 2) (hEtaLe4 _ _)
        · exact hUpZero (j := 2) (hEtaLe4 _ _)
      have hd : ∀ i, Bounded2 (G^[2] g) (pderiv i P) := fun i =>
        bounded_mono71 (linear_bound_le_next_iterate hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (bounded_pderiv hPb i)
      exact ⟨P, _, _, hPb, h1, h2, hVal2 _ (hd _), hVal2 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du localUnit hPb hDifferentialNe hDenomNe3 hDiffBound8 hDenomBound3 hP using hex
  have hlj : ∀ β, AlgOfSize2 (G^[4] g) y (logJacobianDet X.D (η β)) := fun β =>
    alg_of_size_log_jacobian4 hG additionLawsExistIff deriv hS hs (η β) (hEtaLe4 β)
  have hThetaAlg : AlgOfSize2 (G^[2] g) y ϑ := up (i := 1) (by norm_num) hVarthetaSize
  obtain ⟨a₀, basisLift, ha₀, ha₀', hsub, haZeroAlg, hBaseSpec7⟩ : ∃ a₀ basisLift : X.K, a₀ ≠ 0 ∧ basisLift ≠ 0 ∧ a₀ - basisLift = ϑ ∧
      AlgOfSize2 (G^[3] g) y a₀ ∧ AlgOfSize2 (G^[3] g) y basisLift := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) hBase4, up (by norm_num) hBase4⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (additionLawsExistIff.1 E _ _ _ hThetaAlg hThetaAlg).1, up (by norm_num) hThetaAlg⟩
  have hDerivAlg4 : AlgOfSize2 (G^[3] g) y (evalCoeffPoly c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [eval_coeff_poly_eq_aeval_sum c X.T ϑ _ hn]
    refine algOfSize_aeval4 additionLawsExistIff E _ (fun o => ?_)
      (bounded_mono71 ?_ (bounded_sum_coeff_mul_extra_var_pow _ _ _ (bounded_derivative_coeff2 hFrame)))
    · rcases o with _ | j | i
      · exact hThetaAlg
      · exact hUpZero (j := 2) (hS.size.1 j)
      · exact hUpZero (j := 2) (hS.size.2.2 i)
    · have := hFrame.1
      exact linear_bound_le_next_iterate hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let updatedFamily2 : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => logJacobianDet X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image localUnit ∪
      {evalCoeffPoly c X.T ϑ (Polynomial.derivative W), a₀, basisLift}
  have hSpecialized : ∀ x ∈ updatedFamily2, x ≠ 0 ∧ AlgOfSize2 (G^[4] g) y x := by
    intro x hx
    simp only [updatedFamily2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, hUpZero (hEtaLe4 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨hDifferentialNe β, up (by norm_num) (hDiffBound8 β)⟩
    · exact ⟨hDenomNe3 β, up (by norm_num) (hDenomBound3 β)⟩
    · exact ⟨hW', up (by norm_num) hDerivAlg4⟩
    · exact ⟨ha₀, up (by norm_num) haZeroAlg⟩
    · exact ⟨ha₀', up (by norm_num) hBaseSpec7⟩
  let F₀ : Finset X.K := updatedFamily2 ∪ updatedFamily2.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ AlgOfSize2 (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(hSpecialized x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (hSpecialized x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (hSpecialized z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (additionLawsExistIff.1 E _ _ _ (hSpecialized z hz).2 (hSpecialized z hz).2).2.2.2.1
  have hFamilySub : ∀ x ∈ updatedFamily2, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have hEtaMem8 : ∀ β i, η β i ∈ F₀ := fun β i => hFamilySub _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have hDInvMem2 : ∀ β, (logJacobianDet X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (hFamilySub _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have hDuInvMem : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hFamilySub _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have hLocalInvMem : ∀ β, (localUnit β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hFamilySub _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have hInvMem7 : (evalCoeffPoly c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (hFamilySub _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have hA0Mem : a₀ ∈ F₀ :=
    hFamilySub _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hBasisLiftMem : basisLift ∈ F₀ := hFamilySub _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hBPrime : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := linear_bound_le_next_iterate hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := linear_bound_le_next_iterate hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := mul_le_next_iterate3 hG h1 h2
    exact hcard.trans (linear_bound_le_next_iterate hG (k := 2) (b := g) (by omega))
  have hFamilyCard : updatedFamily2.card ≤ G^[5] g := by
    have hAuxBound2 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := mul_le_next_iterate3 hG hBPrime hAuxBound2
    have hThreeLtFour := lv 3 4 (by norm_num)
    have hc : updatedFamily2.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (linear_bound_le_next_iterate hG (k := 4) (b := g) (by omega))
  have hContN : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ updatedFamily2.card + updatedFamily2.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (linear_bound_le_next_iterate hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Bounded2 (G^[6] g) q ∧ UnivariateCoefficientBound (G^[6] g) a ∧
        evaluationHom2 c X.T q ≠ 0 ∧ evaluationHom2 c X.T q * f.1 = evalCoeffPoly c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb hCoeffSpec11 hq hnum using hrep
  have hMul12 : ∀ p r, evalCoeffPoly c X.T ϑ (p * Polynomial.C r) = evalCoeffPoly c X.T ϑ p * evaluationHom2 c X.T r := fun p r => by
    simp only [evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hNG : F₀.card * G^[6] g ≤ G^[7] g := mul_le_next_iterate3 hG hContN le_rfl
  obtain ⟨dl, hdlBounded, hIsUnit, hClearDenom⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, Bounded2 (G^[7] g) dl ∧
      evaluationHom2 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, UnivariateCoefficientBound (G^[8] g) p ∧
        evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine bounded_mono71 ?_ (bounded_prod9 Finset.univ q fun i _ => hqb i)
      simpa using hNG
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans hNG
      have hConstPowLe := lv 6 7 (by norm_num)
      have hAuxBound : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        linear_bound_le_next_iterate hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((hCoeffSpec11 f).1.trans (hConstPowLe.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact bounded_mono71 hAuxBound (bounded_mul20 ((hCoeffSpec11 f).2 k) (bounded_prod9 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hMul12, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = evaluationHom2 c X.T dl ∨ x = (evaluationHom2 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, hF0SubF, hDlInvMem, hFieldGen, hF0, hInvAux, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (evaluationHom2 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = evaluationHom2 c X.T dl ∨ x = (evaluationHom2 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact hIsUnit
      · exact inv_ne_zero hIsUnit
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hPosDiv := lv 7 8 (by norm_num)
  have heAux : ∀ f : {x // x ∈ F}, ∃ p, UnivariateCoefficientBound (G^[8] g) p ∧ evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    intro f
    rcases hFieldGen f.1 f.2 with h | h | h
    · exact hClearDenom ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact bounded_mono71 (linear_bound_le_next_iterate hG (k := 7) (b := g) (by omega)) (bounded_mul20 hdlBounded hdlBounded)
        · exact bounded_zero _
      · rw [h]
        show _ = Polynomial.eval₂ (evaluationHom2 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact bounded_one _
        · exact bounded_zero _
      · rw [h, mul_inv_cancel₀ hIsUnit]
        simp only [evalCoeffPoly, Polynomial.eval₂_one]
  choose el hPolyBound12 heAux using heAux
  have hDlAlg : AlgOfSize2 (G^[8] g) y (evaluationHom2 c X.T dl) := by
    rw [eval_pair_eq_aeval_sum_elim]
    refine algOfSize_aeval4 additionLawsExistIff E _ (fun l => ?_) hdlBounded
    rcases l with j | i
    · exact hUpZero (j := 7) (hS.size.1 j)
    · exact hUpZero (j := 7) (hS.size.2.2 i)
  have hDlInvAlg : AlgOfSize2 (G^[9] g) y (evaluationHom2 c X.T dl)⁻¹ := (additionLawsExistIff.1 E _ _ _ hDlAlg hDlAlg).2.2.2.1
  have hPowLe : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, AlgOfSize2 (G' g) y x := by
    intro x hx
    refine alg_of_size_mono2 hPowLe ?_
    rcases hFieldGen x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) hDlAlg
    · exact hDlInvAlg
  let 𝓜 : ImportedModel γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, hInvAux f.1 f.2⟩
      fr := fun β i => ⟨η β i, hF0SubF _ (hEtaMem8 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, hF0SubF _ (hDuInvMem β)⟩
      u' := fun β => ⟨(localUnit β)⁻¹, hF0SubF _ (hLocalInvMem β)⟩
      twistedBlock := fun β => ⟨(logJacobianDet X.D (η β))⁻¹, hF0SubF _ (hDInvMem2 β)⟩
      monic := ⟨hWAux, fun _ => Polynomial.monic_X⟩
      rank_le_s := fun β => (hη β).2.2
      base_eq := hrk
      step := fun β h => ⟨(hStep17 β h).1, fun i hi => Subtype.ext ((hStep17 β h).2 i hi)⟩ }
  have hmb : ImportedModelSize (G' g) 𝓜 := by
    have hPow18 := lv 1 8 (by norm_num)
    have hNineBound := lv 8 9 (by norm_num)
    refine ⟨?_, bounded_mono71 (hPosDiv.trans (hNineBound.trans hPowLe)) hdlBounded,
      univariateCoefficientBound_mono5 ((show G g ≤ G^[8] g from hPow18).trans (hNineBound.trans hPowLe)) hFrame,
      fun f => univariateCoefficientBound_mono5 (hNineBound.trans hPowLe) (hPolyBound12 f),
      fun β => bounded_mono71 ((show G g ≤ G^[8] g from hPow18).trans (hNineBound.trans hPowLe)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have hLevel06 := lv 0 6 (by norm_num)
    have hPowMono3 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := linear_bound_le_next_iterate hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at hLevel06
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans hPowLe)
  let e : {x // x ∈ F} := ⟨_, hF0SubF _ hInvMem7⟩
  have auxiliaryBlockCompatibility : SatisfiesFrameIdentities 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun hRoot5 i, ?_, ?_⟩
    · show (logJacobianDet X.D (η root))⁻¹ = ∏ i, X.T i
      rw [hRoot5]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_of_cross_mul (hη β).1 (hη (par β)).1 (hDifferentialNe β) (hDenomNe3 β) h3⟩
      · show (du β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hDifferentialNe β)
      · show (localUnit β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hDenomNe3 β)
  have hCardFun2 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      VanishesOnIdeal (differenceChartEquations c) c' → IsUnit (evaluationHom2 c' T' 𝓜.dl) → evalCoeffPoly c' T' Θ 𝓜.W = 0 →
      (∀ f, evaluationHom2 c' T' 𝓜.dl * v' f = evalCoeffPoly c' T' Θ (𝓜.el f)) →
      VanishesOnIdeal (differenceChartEquations (frameValues c X.T ϑ Subtype.val)) (frameValues c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' hWAux hMin2 hW heAux (free X.K X.κ γ (Fin X.s) c X.T hCardFun2 X.basis.1 S c' T' hc') hunit hΘ hv'
  let haStep : {x // x ∈ F} := ⟨a₀, hF0SubF _ hA0Mem⟩
  let sa' : {x // x ∈ F} := ⟨basisLift, hF0SubF _ hBasisLiftMem⟩
  let hbStep : {x // x ∈ F} := ⟨(evaluationHom2 c X.T dl)⁻¹, hDlInvMem⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    alg_of_size_mono2 ((lv 1 9 (by norm_num)).trans hPowLe) hVarthetaSize, fun f => hFs f.1 f.2, ?_, ?_, hIsUnit, hW, heAux, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') auxiliaryBlockCompatibility
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨haStep, sa', hbStep, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hPreserved := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hPreserved (MvPolynomial.X (Sum.inr (some haStep)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [differenceChartEquations, RingHom.mem_ker, map_sub, aeval_X, frameValues, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := hPreserved (MvPolynomial.X (Sum.inr (some hbStep)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [differenceChartEquations, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, frameValues,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_pair_eq_aeval_sum_elim]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hIsUnit))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, frameValues, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← eval_pair_eq_aeval_sum_elim] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hPreserved auxiliaryBlockCompatibility).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := hSpecializes β
    exact ⟨β', π, h⟩

end ArithmeticCore.V.Vojta.Field
