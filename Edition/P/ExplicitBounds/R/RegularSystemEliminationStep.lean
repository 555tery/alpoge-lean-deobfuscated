/- Reading edition
Uses Jacobian dual derivations and coefficient splitting to eliminate regular system
coordinates from polynomial relations, combining explicit complexity and growth bounds to
establish the effective elimination step.
-/

import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.ExplicitBounds.B.BoundedRelationsForRegularCoordinates

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace RegularSystemElimination

def restrictedJacobian {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem exists_jacobian_dual_derivations {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (restrictedJacobian T q).det else 0 := by
  refine ⟨fun k => ∑ l, (restrictedJacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (restrictedJacobian T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (restrictedJacobian T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [restrictedJacobian, mul_comm] using h
  · simpa [restrictedJacobian, mul_comm, hkj, Ne.symm hkj] using h

theorem aeval_restrictedJacobian_det_ne_zero {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : IsRegularSystemAt T q x) :
    aeval x (restrictedJacobian T q).det ≠ 0 := by
  intro hDetZero
  set M := (restrictedJacobian T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hDetZero, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hvNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.sum_eq_compl_of_zero_on
        T _ fun l hl => by simp [w, hl]]
    have hRowEqZero := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, restrictedJacobian, Matrix.of_apply,
      Pi.zero_apply] at hRowEqZero
    rw [← hRowEqZero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hvNeZero (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def gradedPiece {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def systemMonomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, gradedPiece T ρ h j ^ (β j : ℕ)

theorem bounded_systemMonomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, Bounded2 g (ρ i)) (hh : Bounded2 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (systemMonomial T ρ h β) := by
  have hgen : ∀ j, Bounded2 g (gradedPiece T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hg
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable
        _)
  have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ
      (fun j => gradedPiece T ρ h j ^ (β j : ℕ)) fun j _ =>
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (Nat.mul_le_mul_right g
        (Nat.lt_succ_iff.1 (β j).2))
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow (hgen j) (β j : ℕ))
  simpa [systemMonomial] using this

theorem subst_systemMonomial {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    DifferentialSpecialization.RationalExtensions.subst p (systemMonomial T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => DifferentialSpecialization.RationalExtensions.subst p (ρ i))
      (fun o : Option T => o.elim (DifferentialSpecialization.RationalExtensions.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [DifferentialSpecialization.RationalExtensions.subst, systemMonomial, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [gradedPiece]

def polynomialOfBoundedCoeffs {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem bounded_relationPoly {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, Bounded2 b (y β)) :
    Bounded2 (b + card J * D + card (J → Fin (D + 1))) (polynomialOfBoundedCoeffs y) := by
  have hMonomialBounded : ∀ β : J → Fin (D + 1), Bounded2 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hy β) _) (hMonomialBounded β)
  simpa [polynomialOfBoundedCoeffs] using this

theorem subst_relationPoly {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    DifferentialSpecialization.RationalExtensions.subst p (polynomialOfBoundedCoeffs y) =
        DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.boxPolynomial fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.boxPolynomial _),
      DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.aeval_boxPolynomial]
  simp only [polynomialOfBoundedCoeffs, map_sum, map_mul, map_prod, map_pow, DifferentialSpecialization.RationalExtensions.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def splitPowerCoordinates {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def splitCoeff {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename splitPowerCoordinates V)).coeff β

theorem map_sumAlgEquiv_split {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename splitPowerCoordinates V)) = sumAlgEquiv κ N O (DifferentialSpecialization.RationalExtensions.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [DifferentialSpecialization.RationalExtensions.subst]
  | add P Q hP hQ =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [splitPowerCoordinates]

theorem subst_splitCoeff {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : DifferentialSpecialization.RationalExtensions.subst p (splitCoeff V β) = (sumAlgEquiv κ N O
        (DifferentialSpecialization.RationalExtensions.subst p V)).coeff β := by
  rw [← map_sumAlgEquiv_split, coeff_map]
  rfl

theorem eval_map_rename_sumAlgEquiv {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem exists_coeff_ne_zero_and_aeval_zero {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : IsRegularSystemAt T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hSubstNeZero : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hWPrimeNeZero : W' ≠ 0 := fun h => hSubstNeZero ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hBetaMinDegree⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hWPrimeNeZero)
  obtain ⟨hTSpec, hQSpec⟩ := exists_jacobian_dual_derivations T q
  have key := DifferentialSpecialization.PolynomialBounds7.IsBounded3.minimal_degree_coefficient_vanishing
      (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (restrictedJacobian T q).det hTSpec (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_restrictedJacobian_det_ne_zero T q x hx) hQSpec
    (by rw [hW', eval_map_rename_sumAlgEquiv]; exact hW)
        (fun β' hβ' => hBetaMinDegree β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem forward_step_degree_bound {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hGrowth⟩, hGrowthAux⟩ := hS
  have hPowLeG : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hGrowth b)
  have hDoubleAddTwoLeG : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hPowLeG b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hDLeG : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hPowLeG g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hPowLeG g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hPowLeG M L _ le_rfl (by nlinarith))
  have hGMLeGGM : G M ≤ G (G M) := by have := hDoubleAddTwoLeG (G M); omega
  have hMulDLeMulDScale : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hMonoAtG := hmono hg₁
    have := hDoubleAddTwoLeG (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hIdLeG : id ≤ G := fun b => by have := hDoubleAddTwoLeG b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hIdLeG (show 4 ≤ 9 by norm_num) g).trans (hGrowthAux g))

end RegularSystemElimination

open RegularSystemElimination in
theorem regular_system_elimination_step : ParameterRelationFromKernel := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hRhoBounded : ∀ i, Bounded2 (g + 1) (ρ i) :=
      fun i => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (Nat.le_succ g) (hρ i)
  have hh₀ : Bounded2 (g + 1) h := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (Nat.le_succ g) hh
  have hSumCard : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hBetaTermBounded : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (systemMonomial T ρ h β) :=
      fun β => by
    simpa [hSumCard] using bounded_systemMonomial T ρ h (Nat.le_add_left 1 g) hRhoBounded hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.parameterPolynomial
        (systemMonomial T ρ h β)).coeff
        m with hA
  have hEvalAEqCoeff : ∀ m β, aeval p (A m β) = (DifferentialSpecialization.RationalExtensions.subst p (systemMonomial T ρ h β)).coeff
      m :=
    fun m β => (DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.coeff_subst_eq_aeval _ _ _).symm
  have hFunctionCardLt : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hSumCard]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hCoeffSpec⟩ := DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.exists_nonzero_solution_of_mass_lt
      (fun β => DifferentialSpecialization.RationalExtensions.subst p (systemMonomial T ρ h β)) n
    (fun β m i
        hi => by
          rw [DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.coeff_subst_eq_aeval,
              DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.parameter_coeff_zero_of_degree_lt _ m i
                  ((hBetaTermBounded β).1.trans_lt hi),
                          map_zero])
    hFunctionCardLt
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hCoeffSpec
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hEvalAEqCoeff, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hYRelation⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (Nat.le_add_left _ _)
          (DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.bounded_parameter_coeff
              (hBetaTermBounded β) m)) hex
  have hsum : ∑ β, aeval p (y β) • DifferentialSpecialization.RationalExtensions.subst p (systemMonomial T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hYRelation m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hEvalAEqCoeff, mul_comm]
  have hSubstNeZero : DifferentialSpecialization.RationalExtensions.subst p (polynomialOfBoundedCoeffs y) ≠ 0 := by
    rw [subst_relationPoly]
    exact DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.boxPolynomial_ne_zero2
        fun h0 => hβ₀ (congrFun h0 β₀)
  have hEvalSumElim : aeval (Sum.elim (fun j : {i // i ∉ T} => DifferentialSpecialization.RationalExtensions.subst p (ρ j))
      fun o : Option T => o.elim (DifferentialSpecialization.RationalExtensions.subst p h) fun t =>
          X (t : ι)) (DifferentialSpecialization.RationalExtensions.subst p (polynomialOfBoundedCoeffs y)) = 0 := by
    rw [subst_relationPoly, DifferentialSpecialization.RationalExtensions.CoordinateRelationOfKernelBound.aeval_boxPolynomial, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_systemMonomial]
  obtain ⟨β, hBetaSpec, hBetaAux⟩ := exists_coeff_ne_zero_and_aeval_zero T
      (fun i => DifferentialSpecialization.RationalExtensions.subst p (ρ i)) x _ hx _ hSubstNeZero hEvalSumElim
  refine ⟨splitCoeff (polynomialOfBoundedCoeffs y) β, ?_, ?_, ?_⟩
  · have hDegreeAux := forward_step_degree_bound hS hcard hD
    have hb := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_coeff_sum_alg_equiv
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
          (bounded_relationPoly y hyb) splitPowerCoordinates) β
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hSumCard] at hDegreeAux ⊢
    exact hDegreeAux
  · rw [subst_splitCoeff]
    exact hBetaSpec
  · have hOptionEvalEq :
      (fun o : Option T => o.elim (aeval x (DifferentialSpecialization.RationalExtensions.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (DifferentialSpecialization.RationalExtensions.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [subst_splitCoeff, hOptionEvalEq]
    exact hBetaAux

end ArithBounds.ProjectiveEstimates.OrderedLevels
