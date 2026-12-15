/- Reading edition
Uses opposite weight filtrations to determine monomial support weights in Witt linear
combinations and exact slot degrees in homogenized variables and relations.
-/

module
public import P.Roth.W.WittHomogenizationAndSubstitutionSpecs
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def wittCoordinateWeight (f : ι → ℤ) (v : CoordIndex dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem finsupp_weight_neg_witt_coordinate_weight (f : ι → ℤ) (a : WittMultiIndex dep) :
    Finsupp.weight (wittCoordinateWeight p (-f)) a = -Finsupp.weight (wittCoordinateWeight p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, wittCoordinateWeight, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem indicator_weight_eq_sum_slot_degree [DecidableEq ι] (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (wittCoordinateWeight p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (slotDegree p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [slotDegree, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [slotDegree, wittCoordinateWeight, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem index_weight_eq_scaled_finsupp_weight [Fact p.Prime] {n : ℕ} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (wittCoordinateWeight p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, Pi.one_apply, one_mul, coordWeight, wittCoordinateWeight, nsmul_eq_mul]
    push_cast
    ring

private theorem weight_eq_zero_of_mem_support [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : WittMultiIndex dep}
    (ha : Finsupp.weight (wittCoordinateWeight p f) a ≤ 0) {v : CoordIndex dep} (hWitness : v ∈ a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (wittCoordinateWeight p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • wittCoordinateWeight p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) hWitness
    simpa [nsmul_eq_mul, wittCoordinateWeight] using this
  by_contra hNonzero
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm hNonzero)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem witt_degree_bound_variable [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight (dep :=
        dep) p f)) (f l) m (wittVariables p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := dite_eq_left hj
    rw [h]
    exact WittAuxiliary.X_mem_weightFiltration (R := K) (wittCoordinateWeight p f) _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [h0]
    exact zero_mem _

private theorem witt_degree_bound_map_constant [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight (dep :=
        dep) p f)) 0 m (WittVector.map (C : K →+* CoordPolynomial K dep) c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem support_weight_eq_of_opposite_bounds [Fact p.Prime] {x : WittVector p (CoordPolynomial K dep)} {f : ι → ℤ} {γ : ℤ} {m : ℕ}
    (h₁ : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight p f)) γ m x)
    {γ' : ℤ} (h₂ : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight p
        (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj : j ≤ m)
    {a : WittMultiIndex dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (wittCoordinateWeight p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := WittAuxiliary.mem_weightFiltration_iff.1 (h₁ j hj) a ha
  have e₂ := WittAuxiliary.mem_weightFiltration_iff.1 (h₂ j hj) a ha
  rw [finsupp_weight_neg_witt_coordinate_weight] at e₂
  linarith

private theorem witt_degree_bound_approx_inverse [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : WittAuxiliary.HasWittDegreeBound Φ s m y) (n : ℕ) :
    WittAuxiliary.HasWittDegreeBound Φ (s * ((n - 1 : ℕ) : ℤ)) m (teichmullerCofactor p n y) := by
  have ht : WittAuxiliary.HasWittDegreeBound Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa using hy 0 (Nat.zero_le m))
  have hWitness : WittAuxiliary.HasWittDegreeBound Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.neg2
  unfold teichmullerCofactor
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ((ht.pow _).mul (hWitness.pow _)).of_eq2 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem hasWittDegreeBound_sum_C_mul_wittVariables [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight p f)) γ m
      (∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c b) * wittVariables p (fun _ : ι => n) K (l b)) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun b _ =>
    ((witt_degree_bound_map_constant f (c b) m).mul (witt_degree_bound_variable f (l b) m)).of_eq2 (by rw [hf, zero_add])

theorem linear_combination_weight_spec : WittLinearCombinationSupportWeight := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v hWitness
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := hasWittDegreeBound_sum_C_mul_wittVariables (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [zero_mul] at hw
    have h0 := weight_eq_zero_of_mem_support hg hw hWitness
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := hasWittDegreeBound_sum_C_mul_wittVariables (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := hasWittDegreeBound_sum_C_mul_wittVariables (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := support_weight_eq_of_opposite_bounds h₁ h₂ rfl le_rfl ha
    rw [index_weight_eq_scaled_finsupp_weight, hw]
    push_cast
    ring

private theorem witt_degree_bound_homogenized_family [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N + 1) → ℤ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight p f)) (f 0 * m +
        f i.succ) m (cofactorFamily p K m N i) :=
  ((witt_degree_bound_approx_inverse (witt_degree_bound_variable (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m + 1)).mul
    (witt_degree_bound_variable f i.succ m)).of_eq2 (by simp)

theorem homogenized_slot_degree_spec : CofactorFamilySlotDegrees := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (slotDegree p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := witt_degree_bound_homogenized_family (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0
    have h₂ := witt_degree_bound_homogenized_family (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := support_weight_eq_of_opposite_bounds h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [indicator_weight_eq_sum_slot_degree, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem witt_degree_bound_relation [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y : Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (wittCoordinateWeight p f)) (f u) m
      (wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c k) * wittVariables p (fun _ : ι => n) K (y k)) := by
  rw [sub_eq_add_neg]
  exact (witt_degree_bound_variable f u m).add (WittAuxiliary.HasWittDegreeBound.neg2 (((witt_degree_bound_variable f e m).mul
    (hasWittDegreeBound_sum_C_mul_wittVariables (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).of_eq2 (by ring)))

theorem relation_slot_degree_spec : WittLinearRelationSupportDegrees := by
  intro p _ K _ ι _ n N c u e y hCoeff hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (slotDegree p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := witt_degree_bound_relation (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := witt_degree_bound_relation (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← indicator_weight_eq_sum_slot_degree]
    exact support_weight_eq_of_opposite_bounds h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v hWitness => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have huMem : u ∈ A := Finset.mem_insert_self _ _
    have heMem : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := witt_degree_bound_relation (n := n) c u e y g
      (fun k => by simp only [g, if_pos huMem, if_pos heMem, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    simp only [g, if_pos huMem, zero_mul] at hw
    have h0 := weight_eq_zero_of_mem_support hg hw hWitness
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair hCoeff, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hCoeff.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ArithmeticCore.Roth2.Subspace2
