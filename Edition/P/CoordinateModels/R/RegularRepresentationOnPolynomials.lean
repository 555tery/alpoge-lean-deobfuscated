/- Reading edition
Builds dual polynomials from a representation and linear functionals, then restricts the
divided operators to weight-truncated polynomial spaces to obtain a finitely supported
regular representation.
-/

module
public import P.CoordinateModels.D.DifferentialOperatorStructureConstants
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem eq_of_ev_eq_infinite [Infinite K] {P Q : CoordPolynomial K dep} (h : ∀ y : CoordinateFamily p ι K,
    ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : CoordinateFamily p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [ev_X, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

def right_base_of_compatible_forms (t : WittMultiIndex dep →₀ E) (φ : Module.Dual K E) : CoordPolynomial K dep :=
    ∑ I ∈ t.support, monomial I (φ (t I))

theorem dualPoly_coeff (φ : Module.Dual K E) (I : WittMultiIndex dep) : (right_base_of_compatible_forms t φ).coeff I = φ (t I) := by
  classical
  rw [right_base_of_compatible_forms, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem dualPoly_support_subset (φ : Module.Dual K E) : (right_base_of_compatible_forms t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, dualPoly_coeff] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem ev_dualPoly (φ : Module.Dual K E) (y : CoordinateFamily p ι K) : ev K dep y (right_base_of_compatible_forms t φ) =
    φ (val t y) := by
  rw [ev_eq_sum_monomials y _ (dualPoly_support_subset φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [dualPoly_coeff, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem map_algebraMap_self (y : CoordinateFamily p ι K) : CoordinateFamily.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [CoordinateFamily.map]

theorem nonempty_lift_int {A : Type} [CommRing A] (t : WittMultiIndex dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : CoordPolynomial A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : CoordPolynomial A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem translate_dualPoly (h : IsWittRepresentation p K t) (φ : Module.Dual K E) (y : CoordinateFamily p ι K) :
    translateWitt dep K y (right_base_of_compatible_forms t φ) = right_base_of_compatible_forms t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  eq_of_ev_eq_infinite (p := p) fun x => by
    rw [ev_translate_witt, map_algebraMap_self, ev_dualPoly, ev_dualPoly, h.add]
    rfl

theorem D_dualPoly (h : IsWittRepresentation p K t) (φ : Module.Dual K E) (J : WittMultiIndex dep) :
    D p K J (right_base_of_compatible_forms t φ) = right_base_of_compatible_forms t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  eq_of_ev_eq_infinite (p := p) fun y => by
    rw [← coeff_translate_witt, translate_dualPoly h, dualPoly_coeff, ev_dualPoly]
    rfl

theorem mul_eq_sum_proj_mul (h : IsWittRepresentation p K t) (I J : WittMultiIndex dep) : t I * t J =
    ∑ L ∈ t.support, degree_scaleCols_le p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_D_eq_sum (p := p) I J (right_base_of_compatible_forms t φ) (dualPoly_support_subset φ)
  rw [D_dualPoly h, dualPoly_coeff] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [dualPoly_coeff, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem D_mem_weightBelow {γ : ℝ} {Q : CoordPolynomial K dep} (I : WittMultiIndex dep) (h : Q ∈ weightBelow p dep K 1 γ) :
    D p K I Q ∈ weightBelow p dep K 1 (γ - indexWeight p 1 I) := by
  refine mem_weight_lt_iff.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := slot_degree_of_mem_diff_support ha
  have hWeightAdd : indexWeight p 1 b = indexWeight p 1 a + indexWeight p 1 I := by
    rw [← multiIndexWeight_add, indexWeight_eq_sum, indexWeight_eq_sum, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [slotDegree, map_add, Pi.add_apply]
  have := mem_weight_lt_iff.mp h b hb
  linarith

theorem D_mem_truncatedSpace {N : ℝ} (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) (h :
    Q ∈ truncatedSpace p dep K N) : D p K I Q ∈ truncatedSpace p dep K N := by
  refine mem_weight_lt_iff.mpr fun a ha => ?_
  have h1 := mem_weight_lt_iff.mp (D_mem_weightBelow I h) a ha
  have h2 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  linarith

theorem D_eq_zero_of_high_weight {N : ℝ} {I : WittMultiIndex dep} (hI : N < indexWeight p 1 I) {Q :
    CoordPolynomial K dep} (h : Q ∈ truncatedSpace p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weight_lt_iff.mp (D_mem_weightBelow I h) a ha
  have h2 : 0 ≤ indexWeight p 1 a := indexWeight_nonneg (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def reg2 (N : ℝ) : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (D_mem_truncatedSpace I)) <|
    (finite_index_weight_le (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (D_eq_zero_of_high_weight (not_le.mp hlt) Q.2))

theorem reg_apply {N : ℝ} (I : WittMultiIndex dep) (Q : truncatedSpace p dep K N) : (reg2 p dep K N I Q :
    CoordPolynomial K dep) = D p K I Q := rfl

theorem reg_pow_apply {N : ℝ} (I : WittMultiIndex dep) (k : ℕ) (Q : truncatedSpace p dep K N) :
    ((reg2 p dep K N I ^ k) Q : CoordPolynomial K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, reg_apply, ih]

theorem val_reg_apply {N : ℝ} (y : CoordinateFamily p ι K) (Q : truncatedSpace p dep K N) :
    (val (reg2 p dep K N) y Q : CoordPolynomial K dep) = translateWitt dep K y Q := by
  have hs : (wittAdditionPullback p dep K (Q : CoordPolynomial K dep)).support ⊆ (reg2 p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← diff_eq_coeff_addition_pullback, ← reg_apply] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [translateWitt, add_comm, ev_add_taylor _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ev_witt_variables, ← algebraMap_eq, ev_map_monomial, LinearMap.smul_apply, Submodule.coe_smul, reg_apply, mul_comm,
    Algebra.smul_def]

theorem reg_isRepresentation (N : ℝ) : IsWittRepresentation p K (reg2 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [reg_apply, D_zero]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, val_reg_apply, val_reg_apply,
      val_reg_apply, translate_witt_add])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_truncatedSpace_mem (Q : CoordPolynomial K dep) : ∃ N : ℝ, Q ∈ truncatedSpace p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (indexWeight p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : indexWeight p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
