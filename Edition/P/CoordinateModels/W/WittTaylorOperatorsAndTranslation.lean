/- Reading edition
Develops Taylor expansion for Witt addition, proves product and composition formulas for
its coefficient operators, and relates first-order operators to ordinary partial
derivatives.
-/

module
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials
import P.CoordinateModels.S.SlotGradingOfAdditionPullback
import P.CoordinateModels.W.WittAdditionCarryTerms

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem ev_X (z : CoordinateFamily p ι S) (v : CoordIndex dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem ev_eq_of_truncate_eq {z z' : CoordinateFamily p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [ev_X, ev_X]
  exact AdditionPullback.truncate_eq_iff_coeff.1 (h v.1.1) v.1.2 v.2

theorem ev_map_eq (φ : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    φ (ev K dep z Q) = ev K dep (CoordinateFamily.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (CoordinateFamily.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, ev_X, ev_X, CoordinateFamily.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem CoordinateFamily.map_add2 (f : S →+* S') (x y : CoordinateFamily p ι S) : CoordinateFamily.map f (x + y) =
    CoordinateFamily.map f x + CoordinateFamily.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem CoordinateFamily.map_integer_family (f : S →+* S') (z : ι → ℤ) : CoordinateFamily.map f (integerWittPoint p S z) =
    integerWittPoint p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem truncate_map_ev_genericWitt (z : CoordinateFamily p ι S) (l : ι) :
    WittVector.truncate (dep l) (CoordinateFamily.map (ev K dep z : CoordPolynomial K dep →+* S) (wittVariables p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff hj]
  exact ev_X z _

theorem ev_witt_variables (Q : CoordPolynomial K dep) : ev K dep (wittVariables p dep K) Q = Q := by
  have : ev K dep (wittVariables p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt]
    rfl
  exact DFunLike.congr_fun this Q

theorem ev_zero_eq_constant_coeff (Q : CoordPolynomial K dep) : ev K dep (0 : CoordinateFamily p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : CoordinateFamily p ι K) = aeval (0 : CoordIndex dep → K) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem truncate_integer_family_of_mod_eq [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (integerWittPoint p S z l) = WittVector.truncate n (integerWittPoint p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : integerWittPoint p S z' l = integerWittPoint p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [integerWittPoint, integerWittPoint, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem integerWittPoint_coeff_zero (z : ι → ℤ) (l : ι) : (integerWittPoint p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem diff_eq_coeff_addition_pullback (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) : D p K I Q =
    (wittAdditionPullback p dep K Q).coeff I := rfl

private theorem CoordinateFamily.map_map2 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : CoordinateFamily p ι A) : CoordinateFamily.map g (CoordinateFamily.map f z) = CoordinateFamily.map (g.comp f) z := by
  funext l
  ext j
  simp only [CoordinateFamily.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem CoordinateFamily.map_zero5 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CoordinateFamily.map f (0 : CoordinateFamily p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem map_witt_variables_of_map_X {A B : Type} [CommRing A] [CommRing B] (f : CoordPolynomial A dep →+* CoordPolynomial B dep)
    (hf : ∀ v, f (X v) = X v) : CoordinateFamily.map f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [CoordinateFamily.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [AdditionPullback.wittVariables_coeff hj, AdditionPullback.wittVariables_coeff hj, hf]
  · simp [wittVariables, hj]

omit [Fact p.Prime] in
private theorem ev_witt_variables_eq_map (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def pair2 (x η : CoordinateFamily p ι S) : CoordPolynomial (CoordPolynomial K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem pair_addition_pullback (x η : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    pair2 dep K x η (wittAdditionPullback p dep K Q) = ev K dep (x + η) Q := by
  rw [wittAdditionPullback, ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_map2]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, pair2, aevalTower_comp_C, truncate_map_ev_genericWitt]
  congr 1
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem pair_monomial (x η : CoordinateFamily p ι S) (I : WittMultiIndex dep) (R : CoordPolynomial K dep) :
    pair2 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, pair2, aevalTower_C]
  simp only [map_pow, aevalTower_X, ev_X]

omit [Fact p.Prime] in
private theorem pair_eq_sum_of_support_subset (x η : CoordinateFamily p ι S) {G : CoordPolynomial
    (CoordPolynomial K dep) dep} {s : Finset (WittMultiIndex dep)} (hs : G.support ⊆ s) :
    pair2 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => pair_monomial x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem ev_add_taylor (x η : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) {s : Finset (WittMultiIndex dep)}
    (hs : (wittAdditionPullback p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← pair_addition_pullback, pair_eq_sum_of_support_subset x η hs]
  rfl

private theorem coeff_ev_add_variables_eq_ev_diff (x : CoordinateFamily p ι S) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (wittAdditionPullback p dep K Q) =
      ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q := by
    rw [wittAdditionPullback, ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_map2,
      map_witt_variables_of_map_X (A := CoordPolynomial K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
    rw [CoordinateFamily.map, CoordinateFamily.map, WittVector.map_coeff, WittVector.map_coeff, AdditionPullback.wittVariables_coeff hj]
    exact (map_C _ _).trans (congrArg C (ev_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem D_zero : D p K (0 : WittMultiIndex dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (pair2 dep K (wittVariables p dep K) 0 : CoordPolynomial (CoordPolynomial K dep) dep →+* CoordPolynomial K dep) =
      constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, pair2, aevalTower_C, ev_witt_variables, constantCoeff_C]
    · rw [RingHom.coe_coe, pair2, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := pair_addition_pullback (wittVariables p dep K) 0 Q
  rw [add_zero, ev_witt_variables, ← RingHom.coe_coe, h] at h'
  exact h'

theorem constant_coeff_diff (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← ev_zero_eq_constant_coeff (p := p), ← coeff_ev_add_variables_eq_ev_diff, CoordinateFamily.map_zero5, zero_add, ev_witt_variables]

theorem diff_mul [DecidableEq ι] (I : WittMultiIndex dep) (Q R : CoordPolynomial K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [diff_eq_coeff_addition_pullback, map_mul, coeff_mul]
  rfl

theorem slot_degree_of_mem_diff_support [DecidableEq ι] {I a : WittMultiIndex dep} {Q : CoordPolynomial K dep}
    (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  exact AdditionPullback.exists_support_slotDegree_split ha

theorem finite_slotDegree_bounded_indices [Finite ι] [DecidableEq ι] (w : ι →
    ℕ) : {a : WittMultiIndex dep | slotDegree p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : CoordIndex dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : CoordIndex dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem diff_diff_eq_sum_of_support_subset (I J : WittMultiIndex dep) (Q : CoordPolynomial K dep) {s :
    Finset (WittMultiIndex dep)} (hs : (wittAdditionPullback p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : CoordPolynomial K dep, ev K dep (CoordinateFamily.map (C : CoordPolynomial
      (CoordPolynomial K dep) dep →+* CoordPolynomial (CoordPolynomial (CoordPolynomial K dep) dep) dep)
      (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep)
          (wittVariables p dep K))) R = C (C R) := fun R => by
    rw [CoordinateFamily.map_map2]
    have h := ev_map_eq (IsScalarTower.toAlgHom K (CoordPolynomial K dep) (CoordPolynomial (CoordPolynomial
        (CoordPolynomial K dep) dep) dep)) (wittVariables p dep K) R
    rw [ev_witt_variables] at h
    exact h.symm
  rw [diff_eq_coeff_addition_pullback I, wittAdditionPullback, ← coeff_ev_add_variables_eq_ev_diff,
      CoordinateFamily.map_add2, add_assoc, ev_add_taylor _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, coeff_ev_add_variables_eq_ev_diff, ev_witt_variables_eq_map, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_diff_symm (I J : WittMultiIndex dep) (R : CoordPolynomial K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : CoordPolynomial K dep, ev K dep (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial
      (CoordPolynomial K dep) dep) (wittVariables p dep K)) T = C T := fun T => by
    have h := ev_map_eq (IsScalarTower.toAlgHom K (CoordPolynomial K dep) (CoordPolynomial (CoordPolynomial K dep) dep))
        (wittVariables p dep K) T
    rw [ev_witt_variables] at h
    exact h.symm
  rw [diff_eq_coeff_addition_pullback J, wittAdditionPullback, add_comm, ev_add_taylor _ _ R (s :=
      insert I (wittAdditionPullback p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, ev_witt_variables_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, ev_witt_variables_eq_map, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem diff_mul_diff_eq_sum [Finite ι] [DecidableEq ι] (I J : WittMultiIndex dep) :
    D p K I * D p K J =
      ∑ L ∈ (finite_slotDegree_bounded_indices (p := p) (slotDegree p I + slotDegree p J)).toFinset,
          (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    diff_diff_eq_sum_of_support_subset I J Q (s := (finite_slotDegree_bounded_indices (p :=
        p) (slotDegree p I + slotDegree p J)).toFinset ∪ (wittAdditionPullback p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem diff_commute (I J : WittMultiIndex dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, diff_diff_eq_sum_of_support_subset I J Q subset_rfl,
      diff_diff_eq_sum_of_support_subset J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_diff_symm]

theorem diff_map {A : Type} [CommRing A] (f : K →+* A) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := coeff_ev_add_variables_eq_ev_diff (wittVariables p dep A) I Q
  rw [ev_witt_variables_eq_map] at h
  refine Eq.trans ?_ h
  rw [diff_eq_coeff_addition_pullback, wittAdditionPullback, ev, ev]
  exact congrArg (fun G : CoordPolynomial (CoordPolynomial A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem ev_translate_witt (y : CoordinateFamily p ι K) (x : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep x (translateWitt dep K y Q) = ev K dep (CoordinateFamily.map (algebraMap K S) y + x) Q := by
  rw [translateWitt, ev_map_eq, CoordinateFamily.map_add2, CoordinateFamily.map_map2]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  have hC : (ev K dep x : CoordPolynomial K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_map_ev_genericWitt, hC]

theorem translate_witt_zero : translateWitt dep K (0 : CoordinateFamily p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [translateWitt, CoordinateFamily.map_zero5, zero_add, ev_witt_variables]
  rfl

theorem translate_witt_add (y y' : CoordinateFamily p ι K) (Q : CoordPolynomial K dep) : translateWitt dep K (y + y') Q =
    translateWitt dep K y (translateWitt dep K y' Q) := by
  conv_rhs => rw [translateWitt, ev_translate_witt]
  rw [translateWitt, CoordinateFamily.map_add2, add_comm (CoordinateFamily.map _ y), add_assoc]
  rfl

theorem translate_witt_eq_of_truncate_eq {y y' : CoordinateFamily p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    translateWitt dep K y = translateWitt dep K y' := by
  refine ev_eq_of_truncate_eq fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [CoordinateFamily.map, CoordinateFamily.map, WittVector.map_coeff, WittVector.map_coeff,
      AdditionPullback.truncate_eq_iff_coeff.1 (h l) j hj]

theorem coeff_translate_witt (y : CoordinateFamily p ι K) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (translateWitt dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact coeff_ev_add_variables_eq_ev_diff y I Q

theorem translate_witt_diff (y : CoordinateFamily p ι K) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    translateWitt dep K y (D p K I Q) = D p K I (translateWitt dep K y Q) := by
  rw [diff_eq_coeff_addition_pullback I (translateWitt dep K y Q), wittAdditionPullback, ev_translate_witt,
      translateWitt, ← coeff_ev_add_variables_eq_ev_diff, CoordinateFamily.map_add2, CoordinateFamily.map_map2, add_assoc]
  rfl

theorem slot_degree_of_mem_translate_support [DecidableEq ι] {y : CoordinateFamily p ι K} {a : WittMultiIndex dep}
    {Q : CoordPolynomial K dep} (ha : a ∈ (translateWitt dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, slotDegree p a l ≤ slotDegree p b l) ∧ ∀ l, y l = 0 → slotDegree p a l = slotDegree p b l := by
  rw [mem_support_iff, coeff_translate_witt, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : slotDegree p c l = 0 := by
    rw [slotDegree, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hWitness => ?_
    have hFstNe : v.1.1 ≠ l := by
      rintro rfl
      refine hNonzero ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hWitness, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hWitness)]
    simp [hFstNe]
  rw [e, Pi.add_apply, h0, zero_add]

theorem diff_single_X_triangular [DecidableEq ι] (v u : CoordIndex dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : CoordIndex dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [diff_eq_coeff_addition_pullback, AdditionPullback.additionPullback_linear_coeff]
  refine ⟨?_, fun h => ?_, add_mem ?_ (AdditionPullback.carryTerm_coeff_supported u _)⟩
  · rintro rfl
    rw [AdditionPullback.carryTerm_linear_coeff_zero fun h => lt_irrefl _ h.2]
    simp
  · have hNonzero : u ≠ v := by
      rintro rfl
      simp at h
    rw [AdditionPullback.carryTerm_linear_coeff_zero fun hWitness => h.elim (fun h => h hWitness.1.symm) fun h => lt_asymm h hWitness.2]
    simp [hNonzero]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem diff_single_mul [DecidableEq ι] (v : CoordIndex dep) (Q R : CoordPolynomial K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [diff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [D_zero, add_comm]

theorem diff_single_eq_sum_pderiv [Finite ι] [DecidableEq ι] (v : CoordIndex dep) (Q : CoordPolynomial K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : CoordIndex dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : WittMultiIndex dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [diff_eq_coeff_addition_pullback, algHom_C]
    change (C (C c) : CoordPolynomial (CoordPolynomial K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [diff_single_mul, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : CoordIndex dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem pderiv_eq_zero_of_slot_diff_eq_zero [Finite ι] [DecidableEq ι] {l : ι} {Q : CoordPolynomial K dep}
    (h : ∀ v : CoordIndex dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : CoordIndex dep) (hWitness : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := diff_single_eq_sum_pderiv (p := p) v Q
    rw [h v hWitness, Finset.sum_eq_single v, (diff_single_X_triangular v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(diff_single_X_triangular v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hWitness
        have hSndLt : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (AdditionPullback.coord_ext hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end AuxiliaryTheory.CoordinateModels.WittPolynomials
