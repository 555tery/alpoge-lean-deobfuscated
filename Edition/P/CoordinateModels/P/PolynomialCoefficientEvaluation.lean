/- Reading edition
Defines the linear map evaluating a finitely supported family of vectors indexed by
monomials at a Witt-type point, proves its algebraic rules, and shows such families are
determined by all their evaluations.
-/

module

public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ProjectorBlocks
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev evalMonomial (ξ : WittPolynomials.CoordinateFamily p ι K) (I : WittPolynomials.WittMultiIndex dep) : K :=
    WittPolynomials.ev K dep ξ (monomial I 1)

def evalCoeffs (ξ : WittPolynomials.CoordinateFamily p ι K) : (WittPolynomials.WittMultiIndex dep →₀ V) →ₗ[K] V :=
    Finsupp.lsum K fun I => evalMonomial ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem eval_coeffs_eq_sum (ξ : WittPolynomials.CoordinateFamily p ι K) (x : WittPolynomials.WittMultiIndex dep →₀ V) :
    evalCoeffs ξ x = x.sum fun I v => evalMonomial ξ I • v := rfl

omit [Fact p.Prime] in
theorem eval_coeffs_single (ξ : WittPolynomials.CoordinateFamily p ι K) (I : WittPolynomials.WittMultiIndex dep)
    (v : V) : evalCoeffs ξ (Finsupp.single I v) = evalMonomial ξ I • v := by
  rw [eval_coeffs_eq_sum]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem eval_coeffs_on_finset (ξ : WittPolynomials.CoordinateFamily p ι K) (s :
    Finset (WittPolynomials.WittMultiIndex dep)) (f : WittPolynomials.WittMultiIndex dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    evalCoeffs ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, evalMonomial ξ I • f I := by
  rw [eval_coeffs_eq_sum, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem map_eval_coeffs (φ : V →ₗ[K] V') (ξ : WittPolynomials.CoordinateFamily p ι K) (x : WittPolynomials.WittMultiIndex dep →₀ V) :
    φ (evalCoeffs ξ x) = evalCoeffs ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [eval_coeffs_eq_sum, eval_coeffs_eq_sum, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem map_eval_coeffs_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.WittMultiIndex dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : WittPolynomials.CoordinateFamily p ι K) : φ (evalCoeffs ξ x) ∈ N := by
  rw [eval_coeffs_eq_sum, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem eval_coeffs_zero (x : WittPolynomials.WittMultiIndex dep →₀ V) : evalCoeffs (0 :
    WittPolynomials.CoordinateFamily p ι K) x = x 0 := by
  classical
  rw [eval_coeffs_eq_sum, Finsupp.sum_eq_single 0]
  · rw [evalMonomial, WittPolynomials.ev_zero_eq_constant_coeff, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [evalMonomial, WittPolynomials.ev_zero_eq_constant_coeff, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def scaleChain (Q : WittPolynomials.CoordPolynomial K dep) (v : V) : WittPolynomials.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem coeff_eq_coeff_smul (Q : WittPolynomials.CoordPolynomial K dep) (v : V) (I : WittPolynomials.WittMultiIndex dep) :
    scaleChain Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem eval_coeffs_poly_smul (ξ : WittPolynomials.CoordinateFamily p ι K) (Q : WittPolynomials.CoordPolynomial K dep)
    (v : V) : evalCoeffs ξ (scaleChain Q v) = WittPolynomials.ev K dep ξ Q • v := by
  rw [scaleChain, eval_coeffs_on_finset]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : WittPolynomials.WittMultiIndex dep) (Q : WittPolynomials.CoordPolynomial K dep)
    (v : V) : WittPolynomials.WittMultiIndex dep →₀ WittPolynomials.WittMultiIndex dep →₀ V :=
  Finsupp.onFinset (WittPolynomials.wittAdditionPullback p dep K Q).support (fun J =>
      scaleChain (monomial a 1 * WittPolynomials.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [coeff_eq_coeff_smul, WittPolynomials.diff_eq_coeff_addition_pullback, h0])

theorem shift_apply (a J I : WittPolynomials.WittMultiIndex dep) (Q : WittPolynomials.CoordPolynomial K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittPolynomials.D p K J Q).coeff I • v := rfl

theorem eval_eval_coeffs_shift (ξ ε : WittPolynomials.CoordinateFamily p ι K) (a : WittPolynomials.WittMultiIndex dep)
    (Q : WittPolynomials.CoordPolynomial K dep) (v : V) :
    evalCoeffs ξ (evalCoeffs ε (shift p a Q v)) = (evalMonomial ξ a * WittPolynomials.ev K dep (ξ + ε) Q) • v := by
  rw [shift, eval_coeffs_on_finset, map_sum, WittPolynomials.ev_add_taylor ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, eval_coeffs_poly_smul, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem slot_degree_add [DecidableEq ι] (a b : WittPolynomials.WittMultiIndex dep) : WittPolynomials.slotDegree p (a +
    b) = WittPolynomials.slotDegree p a + WittPolynomials.slotDegree p b :=
  funext fun _ => map_add _ _ _

theorem slot_degree_sum_of_shift_ne_zero [DecidableEq ι] {a b J I : WittPolynomials.WittMultiIndex dep} {v :
    V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittPolynomials.slotDegree p a + WittPolynomials.slotDegree p b = WittPolynomials.slotDegree p I +
        WittPolynomials.slotDegree p J := by
  have h1 : I ∈ (monomial a (1 : K) * WittPolynomials.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := WittPolynomials.slot_degree_of_mem_diff_support hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), slot_degree_add, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero_of_eval_eq_zero {Q : WittPolynomials.CoordPolynomial K dep} (h : ∀ ξ :
    WittPolynomials.CoordinateFamily p ι K, WittPolynomials.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : WittPolynomials.CoordinateFamily p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : WittPolynomials.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [WittPolynomials.ev_X, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem map_coeff_eq_zero_of_eval (φ : V →ₗ[K] V') {x : WittPolynomials.WittMultiIndex dep →₀ V} (h : ∀ ξ :
    WittPolynomials.CoordinateFamily p ι K, φ (evalCoeffs ξ x) = 0)
    (I : WittPolynomials.WittMultiIndex dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : WittPolynomials.CoordPolynomial K dep) = 0 := by
    refine eq_zero_of_eval_eq_zero (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, eval_coeffs_eq_sum, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : WittPolynomials.CoordPolynomial K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem map_coeff_mem_of_eval_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.WittMultiIndex dep →₀ V'}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p ι K, φ (evalCoeffs ξ x) ∈ N) (I : WittPolynomials.WittMultiIndex dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    map_coeff_eq_zero_of_eval (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem ext_of_eval_coeffs_eq {x y : WittPolynomials.WittMultiIndex dep →₀ V} (h : ∀ ξ :
    WittPolynomials.CoordinateFamily p ι K, evalCoeffs ξ x = evalCoeffs ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact map_coeff_eq_zero_of_eval (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ProjectorBlocks
