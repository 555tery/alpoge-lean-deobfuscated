/- Reading edition
Embeds a regular polynomial system into nonzero rational coordinates using shifts and
auxiliary variables, preserving tangent directions and controlling equation sizes.
-/

import P.ExplicitBounds.P.ProjectiveFrameCountingReductions

noncomputable section
open scoped Classical

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.RegularSystemFrameConstruction
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial ArithmeticCore.V.Vojta

variable {ι : Type} [Fintype ι]

theorem pderiv_aeval_chain_rule {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aeval_aeval {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_pderiv_var {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem aeval_pderiv_var_add_const {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, aeval_pderiv_var]

theorem directional_derivative_var {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [aeval_pderiv_var, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem directional_derivative_var_add_const {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [aeval_pderiv_var_add_const, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem directional_derivative_aeval_coord {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = segmentPoint y (u ∘ coord) p := by
  have hAevalComp : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aeval_aeval]; simp only [hy]
  simp only [pderiv_aeval_chain_rule, map_sum, map_mul, hAevalComp, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, segmentPoint, Function.comp_apply]

theorem var_add_const_bounds {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ coeffL1Norm (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (coeff_l1_norm_add_le _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, coeff_l1_norm_monomial, coeff_l1_norm_monomial]
    simp

theorem small_X {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : Construction6.Small2 N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show coeffL1Norm (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, coeff_l1_norm_monomial]
  simp; omega

theorem small_of_bounded {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : Bounded2 c P) :
    Construction6.Small2 N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev IsAdapted := {l : ι // l ∉ Set.range e}

abbrev NonvanishingIndices := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev Variants2 := IsAdapted e ⊕ Unit ⊕ NonvanishingIndices y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem add_shift_ne_zero (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem nat_abs_shift_le_one (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem card_eq_add_card_complement : Fintype.card ι = s + Fintype.card (IsAdapted e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (IsAdapted e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ Variants2 e y ξ)

def coord2 (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem coord_embedding2 (a : Fin s) : coord2 e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [coord2, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem coord_complement2 (l : IsAdapted e) : coord2 e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [coord2, dif_neg l.2]

def value2 : Variants2 e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def trivialAbelianVariety : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => value2 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (coord2 e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem aeval_subst_eq_coordinate (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (trivialAbelianVariety e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, coord_embedding2, trivialAbelianVariety, shift, hy a]
  · have := coord_complement2 e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, trivialAbelianVariety, value2]

omit [Fintype ι] [Fintype Φ] in
theorem aeval_subst_polynomial (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (trivialAbelianVariety e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aeval_aeval]; simp only [aeval_subst_eq_coordinate e y ξ E hy]

omit [Fintype Φ] in
theorem directional_derivative_subst (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (trivialAbelianVariety e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        segmentPoint y (u ∘ coord2 e y ξ E) P :=
  directional_derivative_aeval_coord _ _ _ _ (aeval_subst_eq_coordinate e y ξ E hy) (fun _ _ => aeval_pderiv_var_add_const _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def equation2 : Variants2 e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem directional_derivative_equation (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : IsAdapted e) :
    ∑ m, u m * aeval (trivialAbelianVariety e y ξ E) (pderiv m (equation2 e y ξ E ρ (.inl l))) =
      segmentPoint y (u ∘ coord2 e y ξ E) (ρ l) :=
  directional_derivative_subst e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem directional_derivative_fixed_coord (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (trivialAbelianVariety e y ξ E) (pderiv m (equation2 e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  directional_derivative_var_add_const _ _ _ _

omit [Fintype Φ] in
theorem directional_derivative_graph (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : NonvanishingIndices y ξ) :
    ∑ m, u m * aeval (trivialAbelianVariety e y ξ E) (pderiv m (equation2 e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - segmentPoint y (u ∘ coord2 e y ξ E) (ξ i) := by
  simp only [equation2, map_sub, mul_sub, Finset.sum_sub_distrib, directional_derivative_var,
      directional_derivative_subst e y ξ E hy]

def regularCoordinateMap (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (IsAdapted e → ℚ) where
  toFun v := (fun a => v (e a), fun l => segmentPoint y v (ρ l))
  map_add' v w := by
    ext <;> simp [segmentPoint, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [segmentPoint, Finset.mul_sum, mul_assoc]

theorem regular_coordinate_map_injective {ρ : ι → MvPolynomial ι ℤ} (hT : IsRegularSystemAt (Finset.univ.map e) ρ y) :
    Function.Injective (regularCoordinateMap e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hWitness
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst hWitness) a
    simpa [regularCoordinateMap] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd hWitness) ⟨i, hi'⟩
    simp only [regularCoordinateMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem regular_coordinate_map_surjective {ρ : ι → MvPolynomial ι ℤ} (hT : IsRegularSystemAt (Finset.univ.map e) ρ y) :
    Function.Surjective (regularCoordinateMap e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (regular_coordinate_map_injective e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_eq_add_card_complement e]

theorem exists_dual_tangent_vectors {ρ : ι → MvPolynomial ι ℤ} (hT : IsRegularSystemAt (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : IsAdapted e),
        segmentPoint y (v a) (ρ l) = 0 := by
  choose v hWitness using fun a : Fin s => regular_coordinate_map_surjective e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (hWitness a)) b
    simpa [regularCoordinateMap] using this
  · have := congrFun (congrArg Prod.snd (hWitness a)) l
    simp only [regularCoordinateMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem linear_independent_of_identity_minor {v : Fin s → ι → ℚ}
    (hWitness : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [hWitness]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem aeval_jacobian_det_ne_zero (hy : ∀ a, y (e a) ≠ 0) (hT : IsRegularSystemAt (Finset.univ.map e) ρ y) :
    aeval (trivialAbelianVariety e y ξ E) (ProjectiveEstimates.OrderedLevels.dependentJacobianDet
        fun k => equation2 e y ξ E ρ (E k)) ≠ 0 := by
  rw [ProjectiveEstimates.OrderedLevels.dependentJacobianDet, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have hWeightedPderivSumZero : ∀ q, ∑ m, u m * aeval (trivialAbelianVariety e y ξ E) (pderiv m (equation2 e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have hWitness : u ∘ coord2 e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [coord_embedding2, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := hWeightedPderivSumZero (.inl ⟨i, hi'⟩)
      rw [directional_derivative_equation e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun hWitness l
    simpa [coord_complement2, u] using this
  · have := hWeightedPderivSumZero (.inr (.inl t))
    rw [directional_derivative_fixed_coord] at this
    simpa [u] using this
  · have := hWeightedPderivSumZero (.inr (.inr i))
    rw [directional_derivative_graph e y ξ E ρ hy, hWitness] at this
    simpa [segmentPoint, u] using this

def auxiliaryTangent2 (v : Fin s → ι → ℚ) (a : Fin s) : Variants2 e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => segmentPoint y (v a) (ξ i)

def augmentedIdentityMatrix (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      auxiliaryTangent2 e y ξ v a (E k)

omit [Fintype Φ] in
theorem tangent_comp_coord {v : Fin s → ι → ℚ} (hWitness : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    augmentedIdentityMatrix e y ξ E v a ∘ coord2 e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [augmentedIdentityMatrix, coord_embedding2, hWitness]
  · have h' : coord2 e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := coord_complement2 e y ξ E ⟨l, h⟩
    simp [augmentedIdentityMatrix, h', auxiliaryTangent2]

omit [Fintype Φ] in
theorem tangent_satisfies_auxiliary_system (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (hWitness : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (hvRho : ∀ a (l : IsAdapted e), segmentPoint y (v a) (ρ l) = 0) :
    ProjectiveEstimates.LevelBounds.TangentKernelBasis
        (fun k => equation2 e y ξ E ρ (E k)) (trivialAbelianVariety e y ξ E) (augmentedIdentityMatrix e y ξ E v) := by
  refine ⟨fun a b => by simp [augmentedIdentityMatrix], fun a k => ?_⟩
  have key : ∀ q, ∑ m, augmentedIdentityMatrix e y ξ E v a m * aeval (trivialAbelianVariety e y ξ E)
      (pderiv m (equation2 e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [directional_derivative_equation e y ξ E ρ hy, tangent_comp_coord e y ξ E hWitness]
      exact hvRho a l
    · rw [directional_derivative_fixed_coord]
      simp [augmentedIdentityMatrix, auxiliaryTangent2]
    · rw [directional_derivative_graph e y ξ E ρ hy, tangent_comp_coord e y ξ E hWitness]
      simp [augmentedIdentityMatrix, auxiliaryTangent2]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem small_subst {N : ℕ} (hN : 2 ≤ N) (l : ι) : Construction6.Small2 N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := var_add_const_bounds (coord2 e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := nat_abs_shift_le_one y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem small_auxiliary_equation {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, Construction6.Small2 N b (ρ i))
    (hξ : ∀ i, Bounded2 c (ξ i))
    (q : Variants2 e y ξ) : Construction6.Small2 N (2 * (b + c) + 2) (equation2 e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (Construction6.small_polynomial_calculus ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (small_subst e y ξ E hN)
    exact (Construction6.small_polynomial_calculus _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [equation2]
    obtain ⟨h1, h2⟩ := var_add_const_bounds (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (Construction6.small_polynomial_calculus ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (small_of_bounded hN (hξ i))
      (small_subst e y ξ E hN)
    have hn := (Construction6.small_polynomial_calculus _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (Construction6.small_polynomial_calculus _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (small_X hN _) hn
    simp only [equation2]
    rw [sub_eq_add_neg]
    exact (Construction6.small_polynomial_calculus _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem aeval_auxiliary_equation_eq_zero (hy : ∀ a, y (e a) ≠ 0) (hT : IsRegularSystemAt (Finset.univ.map e) ρ y)
    (q : Variants2 e y ξ) :
    aeval (trivialAbelianVariety e y ξ E) (equation2 e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [equation2]
    rw [aeval_subst_polynomial e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [equation2, trivialAbelianVariety, value2]
  · simp only [equation2]
    rw [map_sub, aeval_subst_polynomial e y ξ E hy]
    simp [trivialAbelianVariety, value2]

omit [Fintype ι] [Fintype Φ] in
theorem extended_coord_ne_zero (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : trivialAbelianVariety e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [trivialAbelianVariety, value2] using add_shift_ne_zero y l
    · norm_num [trivialAbelianVariety, value2]
    · simpa [trivialAbelianVariety, value2] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem exists_bounded_polynomial_eval_eq_coordinate {c : ℕ} (hξ : ∀ i, Bounded2 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ trivialAbelianVariety e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (Construction6.small_polynomial_calculus ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (small_X le_rfl _)
        (by omega),
      by simp [trivialAbelianVariety]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [trivialAbelianVariety, value2]
      obtain ⟨h1, h2⟩ := var_add_const_bounds (l : ι) (shift y l)
      have := nat_abs_shift_le_one y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [trivialAbelianVariety, value2]⟩
      show coeffL1Norm (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, coeff_l1_norm_monomial]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (Construction6.small_polynomial_calculus ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [trivialAbelianVariety, value2]⟩

end System

end ArithBounds.CountingFieldsBounds2.TowerConstants2.RegularSystemFrameConstruction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
    CountingFieldsBounds2.TowerConstants2.RegularSystemFrameConstruction

theorem regular_system_torus_embedding : RegularSystemFrameConstruction := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, hVSpec, hvRho⟩ := exists_dual_tangent_vectors e y hT
  let E := (Fintype.equivFin (Variants2 e y ξ)).symm
  refine ⟨v, Fintype.card (Variants2 e y ξ), fun k => equation2 e y ξ E ρ (E k), trivialAbelianVariety e y ξ E,
    augmentedIdentityMatrix e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), linear_independent_of_identity_minor e hVSpec,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨small_auxiliary_equation e y ξ E ρ hN hρ hξ (E k), aeval_auxiliary_equation_eq_zero e y ξ E ρ hy hT (E k)⟩,
    aeval_jacobian_det_ne_zero e y ξ E ρ hy hT, extended_coord_ne_zero e y ξ E hy,
        tangent_satisfies_auxiliary_system e y ξ E ρ hy hVSpec hvRho,
    fun a => rfl, fun i => ⟨by simp [trivialAbelianVariety, value2], fun a => by simp [augmentedIdentityMatrix, auxiliaryTangent2]⟩,
    exists_bounded_polynomial_eval_eq_coordinate e y ξ E hξ⟩
  have h1 := card_eq_add_card_complement e
  have h2 : Fintype.card (NonvanishingIndices y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [Variants2, Fintype.card_sum, Fintype.card_unit]
  omega

end ArithBounds.CountingFieldsBounds2.TowerConstants2

end
