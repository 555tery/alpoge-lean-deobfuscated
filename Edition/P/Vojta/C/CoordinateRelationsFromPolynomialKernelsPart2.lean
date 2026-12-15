/- Reading edition
Uses bounded polynomial coefficients, Jacobian dual derivations, and a kernel bound to
obtain a polynomial relation between a selected coordinate and the free coordinates.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds
public import P.Arithmetic.V.VanishingOfLowestDegreeCoefficients

public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace RegularPointHeightFromSmallSolutions

def splitVariables2 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_splitVariables {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (splitVariables2 Q) := by
  unfold subst splitVariables2
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst_eq_aeval_coeff {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((splitVariables2 Q).coeff m) := by
  rw [subst_eq_map_splitVariables, coeff_map]
  rfl

theorem coeff_coeff_sum_alg_equiv8 {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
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

theorem totalDegree_coeff_sumAlgEquiv_le2 {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_coeff_sum_alg_equiv8] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [degree_sumElim] at hle
  change γ.degree ≤ _
  omega

theorem coeff_splitVariables_eq_zero_of_degree_lt {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (splitVariables2 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree := le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [splitVariables2, PolynomialBoundProperties.coeff_coeff_sum_alg_equiv8] using key

theorem bounded_coeff_splitVariables {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ} (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((splitVariables2 Q).coeff m) :=
  PolynomialBoundProperties.bounded_coeff_sum_alg_equiv7 (PolynomialBoundProperties.bounded_rename25 hQ _) m

def complementJacobian3 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_sum_compl_of_vanishing {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem aeval_jacobian_det_ne_zero2 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : IsRegularSystemAt T q x) : aeval x (complementJacobian3 T q).det ≠ 0 := by
  intro hDetZero
  set M := (complementJacobian3 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hDetZero, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hvNeZero, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_sum_compl_of_vanishing T _ fun l hl => by simp [w, hl]]
    have hRowEqZero := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, complementJacobian3, Matrix.of_apply,
      Pi.zero_apply] at hRowEqZero
    rw [← hRowEqZero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hvNeZero (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem exists_derivations_dual_jacobian {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (complementJacobian3 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (complementJacobian3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (complementJacobian3 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (complementJacobian3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [complementJacobian3, mul_comm] using h
  · simpa [complementJacobian3, mul_comm, hkj, Ne.symm hkj] using h

theorem eval_map_sumAlgEquiv_eq_aeval_sumElim {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) = aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def exponentFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem exponentFinsupp_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponentFinsupp : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponentFinsupp] using DFunLike.congr_fun h j)

def boxPolynomial {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponentFinsupp β) (a β)

theorem coeff_boxPolynomial_exponentFinsupp {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (boxPolynomial a).coeff (exponentFinsupp β) = a β := by
  classical
  rw [boxPolynomial, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (exponentFinsupp_injective h) hβ'
  · simp

theorem coeff_boxPolynomial_eq_zero_or {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (boxPolynomial a).coeff α = 0 ∨ ∃ β, (boxPolynomial a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), exponentFinsupp β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, coeff_boxPolynomial_exponentFinsupp a β⟩
  · refine .inl ?_
    rw [boxPolynomial, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem totalDegree_boxPolynomial_le2 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (boxPolynomial a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (exponentFinsupp β) j = ∑ j, (β j : ℕ) := by simp [exponentFinsupp]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_boxPolynomial {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A] [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (boxPolynomial a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [boxPolynomial, aeval_monomial, Finsupp.prod_fintype, exponentFinsupp, Algebra.smul_def]

theorem boxPolynomial_ne_zero2 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : boxPolynomial a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_boxPolynomial_exponentFinsupp a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)


def auxGenerator {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def auxMonomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, auxGenerator T ρ l j ^ (β j : ℕ)

theorem bounded_auxMonomial {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, Bounded2 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    Bounded2 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (auxMonomial T ρ l β) := by
  have hgen : ∀ j, Bounded2 g (auxGenerator T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact PolynomialBoundProperties.polynomial_bound_mono hg (PolynomialBoundProperties.bounded_X _)
  have := PolynomialBoundProperties.bounded_prod17 Finset.univ (fun j => auxGenerator T ρ l j ^ (β j : ℕ)) fun j _ =>
    PolynomialBoundProperties.polynomial_bound_mono (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (PolynomialBoundProperties.bounded_pow (hgen j) (β j : ℕ))
  simpa [auxMonomial] using this

theorem subst_auxMonomial {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (auxMonomial T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, auxMonomial, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [auxGenerator]

theorem exists_nonzero_solution_of_mass_lt {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F] (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0) (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponentFinsupp m)
  have hKerNeBot : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hmEqFinEncoding : m = exponentFinsupp fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponentFinsupp]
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

theorem hasSmallAuxPolynomial_of_vanishing_sum {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ) (hx : IsRegularSystemAt T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (auxMonomial T ρ l β) = 0) :
    HasBoundedRelation (card ({i // i ∉ T} ⊕ Option T) * D) r fun o : Option T => o.elim (x l) fun t => x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := boxPolynomial a with hCast2
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [hCast2, aeval_boxPolynomial, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_auxMonomial]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have hWNeZero : W' ≠ 0 := fun h => boxPolynomial_ne_zero2 ha ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hBetaMinDegree⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hWNeZero)
  obtain ⟨witness, hWitnessSpec⟩ := exists_derivations_dual_jacobian T q
  have key := ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2.differential_specialization_bound (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (complementJacobian3 T q).det witness (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (aeval_jacobian_det_ne_zero2 T q x hx) hWitnessSpec
    (by rw [hW', eval_map_sumAlgEquiv_eq_aeval_sumElim]; exact hW) (fun β' hβ' => hBetaMinDegree β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (totalDegree_coeff_sumAlgEquiv_le2 W β).trans (totalDegree_boxPolynomial_le2 a)
  · rw [hW', coeff_coeff_sum_alg_equiv8]
    rcases coeff_boxPolynomial_eq_zero_or a (Finsupp.sumElim β α) with h | ⟨β', h⟩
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

end RegularPointHeightFromSmallSolutions
open RegularPointHeightFromSmallSolutions in
theorem coordinate_relation_of_kernel_bound : RegularPointHeightFromSmallSolutions := by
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
  have hBetaDegreeBound : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), Bounded2 n (auxMonomial T ρ l β) :=
    fun β => bounded_auxMonomial T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (splitVariables2 (auxMonomial T ρ l β)).coeff m with hA
  have hEvalCoeff : ∀ m β, aeval p (A m β) = (subst p (auxMonomial T ρ l β)).coeff m :=
    fun m β => (coeff_subst_eq_aeval_coeff _ _ _).symm
  have hFunctionCardLt : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (indexCard * g + 1) * (D + 1) := by
      calc n + 1 ≤ indexCard * (D * g) + (indexCard * g + D + 1) := by omega
        _ = (indexCard * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((indexCard * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ indexCard := by rw [hSumCard, pow_succ']
  obtain ⟨a₀, ha₀, hLinearRelation⟩ := exists_nonzero_solution_of_mass_lt (fun β => subst p (auxMonomial T ρ l β)) n
    (fun β m i hi => by rw [coeff_subst_eq_aeval_coeff, coeff_splitVariables_eq_zero_of_degree_lt _ m i ((hBetaDegreeBound β).1.trans_lt hi), map_zero])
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
    (fun m β => PolynomialBoundProperties.polynomial_bound_mono (by omega) (bounded_coeff_splitVariables (hBetaDegreeBound β) m)) hex
  have hsum : ∑ β, a β • subst p (auxMonomial T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← haRelation m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hEvalCoeff, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg (p k))
  obtain ⟨H, hHNonneg, hHDegree, hHRel, hHSpec⟩ :=
    hasSmallAuxPolynomial_of_vanishing_sum p T ρ x l a _ hx ha haHeight (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have hLeIterateG : indexCard ≤ G^[1] g := by
    rw [hSumCard]
    exact hG.val_add_le (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.twice_pow_le (hG.val_add_le (hG.val_prod_le_add hLeIterateG (hG.le_growth_iterate 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.val_add_le h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.val_add_le (hG.twice_pow_le h5 (hG.up hLeIterateG (by norm_num)))
      (hG.val_prod_le_add (hG.up hLeIterateG (by norm_num)) (hG.val_prod_le_add h4 (hG.le_growth_iterate 4 g)))
  have hGLeGPrime : G g₁ ≤ G' g := hL.le (hG.growth_le_step h7) (by norm_num)
  have hMulDLeGPrime : indexCard * D ≤ G' g := hL.le (hG.val_prod_le_add (hG.up hLeIterateG (by norm_num)) h4) (by norm_num)
  exact ⟨H, hHNonneg, hHDegree.trans hMulDLeGPrime,
    fun α => (hHRel α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeGPrime) hr0), hHSpec⟩

end ArithmeticCore.V.Main7.SubstMap
