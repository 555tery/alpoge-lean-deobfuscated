/- Reading edition
Uses polynomial coefficient extraction, Jacobian derivations, and a bounded kernel vector
to obtain a polynomial relation between a chosen coordinate and the free coordinates.
-/

import P.ExplicitBounds.R.RegularSystemsAndExtensionReductions
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds
import P.ExplicitBounds.D.DerivationsAndLowestDegreeCoefficients
import P.Vojta.G.GrowthIterationAndJumpClosurePart2

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.RationalExtensions
open ArithmeticCore ArithmeticCore.V _root_.StatementData MvPolynomial ArithmeticCore.V.Vojta DifferentialSpecialization.PolynomialBounds7
open Fintype (card)

namespace CoordinateRelationOfKernelBound

def parameterPolynomial {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_parameterPolynomial {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (parameterPolynomial Q) := by
  unfold subst parameterPolynomial
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst_eq_aeval {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((parameterPolynomial Q).coeff m) := by
  rw [subst_eq_map_parameterPolynomial, coeff_map]
  rfl

theorem coeff_coeff_sum_alg_equiv {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem degree_sumElim {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem totalDegree_sumAlgEquiv_coeff_le {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_coeff_sum_alg_equiv] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [degree_sumElim] at hle
  change γ.degree ≤ _
  omega

theorem parameter_coeff_zero_of_degree_lt {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (parameterPolynomial Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [parameterPolynomial, PolynomialBounds7.PolynomialBoundProperties.coeff_coeff_sum_alg_equiv] using key

theorem bounded_parameter_coeff {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((parameterPolynomial Q).coeff m) :=
  PolynomialBounds7.PolynomialBoundProperties.bounded_coeff_sum_alg_equiv
      (PolynomialBounds7.PolynomialBoundProperties.bounded_rename hQ _) m

def restrictedJacobian {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_compl_of_zero_on {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aeval_restrictedJacobian_det_ne_zero2 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : IsRegularSystemAt T q x) :
        aeval x (restrictedJacobian T q).det ≠ 0 := by
  intro hDetZero
  set M := (restrictedJacobian T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hDetZero, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hvNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_compl_of_zero_on T _ fun l hl => by simp [w, hl]]
    have hRowEqZero := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, restrictedJacobian, Matrix.of_apply,
      Pi.zero_apply] at hRowEqZero
    rw [← hRowEqZero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hvNeZero (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem exists_jacobian_dual_derivations {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (restrictedJacobian T q).det else 0 := by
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

theorem eval_map_rename_sumAlgEquiv {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def exponentVector2 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem stageExponent_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponentVector2 : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponentVector2] using DFunLike.congr_fun h j)

def boxPolynomial {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponentVector2 β) (a β)

theorem boxPolynomial_coeff_stageExponent {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (boxPolynomial a).coeff (exponentVector2 β) = a β := by
  classical
  rw [boxPolynomial, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (stageExponent_injective h) hβ'
  · simp

theorem boxPolynomial_coeff_zero_or_entry {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (boxPolynomial a).coeff α = 0 ∨ ∃ β, (boxPolynomial a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), exponentVector2 β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, boxPolynomial_coeff_stageExponent a β⟩
  · refine .inl ?_
    rw [boxPolynomial, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem boxPolynomial_totalDegree_le {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (boxPolynomial a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (exponentVector2 β) j = ∑ j, (β j : ℕ) := by simp [exponentVector2]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_boxPolynomial {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (boxPolynomial a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [boxPolynomial, aeval_monomial, Finsupp.prod_fintype, exponentVector2, Algebra.smul_def]

theorem boxPolynomial_ne_zero2 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : boxPolynomial a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := boxPolynomial_coeff_stageExponent a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def relationsAndVariables {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def equationCoordinateProduct {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, relationsAndVariables T ρ l j ^ (β j : ℕ)

theorem bounded_equationCoordinateProduct {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded2 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (equationCoordinateProduct T ρ l β) := by
  have hgen : ∀ j, Bounded2 g (relationsAndVariables T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hg (PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
  have := PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ
      (fun j => relationsAndVariables T ρ l j ^ (β j : ℕ)) fun j _ =>
    PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (PolynomialBounds7.PolynomialBoundProperties.bounded_pow (hgen j) (β j : ℕ))
  simpa [equationCoordinateProduct] using this

theorem subst_equationCoordinateProduct {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (equationCoordinateProduct T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, equationCoordinateProduct, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [relationsAndVariables]

theorem exists_nonzero_solution_of_mass_lt {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponentVector2 m)
  have hKerNeBot : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hmEqFinEncoding : m = exponentVector2 fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponentVector2]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hmEqFinEncoding]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem ht_zero {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem relation_of_product_dependence {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : IsRegularSystemAt T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (equationCoordinateProduct T ρ l β) = 0) :
    hasSmallHeightRelation (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := boxPolynomial a with hCast2
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [hCast2, aeval_boxPolynomial, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_equationCoordinateProduct]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have hWNeZero : W' ≠ 0 := fun h => boxPolynomial_ne_zero2 ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hBetaMinDegree⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hWNeZero)
  obtain ⟨rho, hRhoSpec⟩ := exists_jacobian_dual_derivations T q
  have key := DifferentialSpecialization.PolynomialBounds7.IsBounded3.minimal_degree_coefficient_vanishing
      (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (restrictedJacobian T q).det rho (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_restrictedJacobian_det_ne_zero2 T q x hx) hRhoSpec
    (by rw [hW', eval_map_rename_sumAlgEquiv]; exact hW)
        (fun β' hβ' => hBetaMinDegree β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (totalDegree_sumAlgEquiv_coeff_le W β).trans (boxPolynomial_totalDegree_le a)
  · rw [hW', coeff_coeff_sum_alg_equiv]
    rcases boxPolynomial_coeff_zero_or_entry a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, ht_zero]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have hElimEqComp : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, hElimEqComp]
    exact key

end CoordinateRelationOfKernelBound
open CoordinateRelationOfKernelBound in
theorem coordinate_relation_of_kernel_bound : CoordinateRelationOfKernelBound := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hSumCard : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set indexCard := card ({i // i ∉ T} ⊕ Option T) with hCoeffBound3
  set D := (indexCard * g + 1) ^ card ι with hD
  set n := indexCard * (D * g) with hn
  have hBetaDegreeBound : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (equationCoordinateProduct T ρ l β) :=
    fun β => bounded_equationCoordinateProduct T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (parameterPolynomial (equationCoordinateProduct T ρ l β)).coeff m with hA
  have hEvalCoeff : ∀ m β, aeval p (A m β) = (subst p (equationCoordinateProduct T ρ l β)).coeff m :=
    fun m β => (coeff_subst_eq_aeval _ _ _).symm
  have hFunctionCardLt : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (indexCard * g + 1) * (D + 1) := by
      calc n + 1 ≤ indexCard * (D * g) + (indexCard * g + D + 1) := by omega
        _ = (indexCard * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((indexCard * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ indexCard := by rw [hSumCard, pow_succ']
  obtain ⟨a₀, ha₀, hLinearRelation⟩ := exists_nonzero_solution_of_mass_lt (fun β => subst p (equationCoordinateProduct T ρ l β)) n
    (fun β m i hi => by rw [coeff_subst_eq_aeval, parameter_coeff_zero_of_degree_lt _ m i ((hBetaDegreeBound β).1.trans_lt hi),
                          map_zero])
    hFunctionCardLt
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) hLinearRelation
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hEvalCoeff, mul_comm]
  set g₁ := (D + 1) ^ indexCard + n with hg₁
  obtain ⟨a, ha, haHeight, haRelation⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) (bounded_parameter_coeff (hBetaDegreeBound β) m)) hex
  have hsum : ∑ β, a β • subst p (equationCoordinateProduct T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← haRelation m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hEvalCoeff, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg (p k))
  obtain ⟨H, hHNonneg, hHDegree, hHRel, hHSpec⟩ :=
    relation_of_product_dependence p T ρ x l a _ hx ha haHeight (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have hLeIterateG : indexCard ≤ G^[1] g := by
    rw [hSumCard]
    exact hG.add_le_of_common_bound (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.pow_le_iterate_succ2 (hG.add_le_of_common_bound (hG.mul_le_iterate_succ hLeIterateG (hG.le_iterate 1 g))
        (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.add_le_of_common_bound h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.add_le_of_common_bound (hG.pow_le_iterate_succ2 h5 (hG.up hLeIterateG (by norm_num)))
      (hG.mul_le_iterate_succ (hG.up hLeIterateG (by norm_num)) (hG.mul_le_iterate_succ h4 (hG.le_iterate 4 g)))
  have hGLeGPrime : G g₁ ≤ G' g := hL.le (hG.apply_le_of_bound h7) (by norm_num)
  have hMulDLeGPrime : indexCard * D ≤ G' g := hL.le (hG.mul_le_iterate_succ (hG.up hLeIterateG (by norm_num)) h4) (by norm_num)
  exact ⟨H, hHNonneg, hHDegree.trans hMulDLeGPrime,
    fun α => (hHRel α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeGPrime) hr0), hHSpec⟩

end ArithBounds.DifferentialSpecialization.RationalExtensions
