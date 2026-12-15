/- Reading edition
Establishes weighted degree bounds for Witt vectors of polynomials under integer tuple
weights scaled by powers of p, covering variables, constants, linear combinations,
approximate inverses and twisted relation variables, with exact slot degree computations.
-/

import P.ExplicitBounds.W.WittWeightStatementDefinitions
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def scaledWittWeight (f : ι → ℤ) (v : CoordIndex dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem weight_tupleExpWeight_neg (f : ι → ℤ) (a : WittMultiIndex dep) :
    Finsupp.weight (scaledWittWeight p (-f)) a = -Finsupp.weight (scaledWittWeight p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, scaledWittWeight, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem weight_indicator_eq_sum_slotDegree [DecidableEq ι] (T : Finset ι) (a : WittMultiIndex dep) :
    Finsupp.weight (scaledWittWeight p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (slotDegree p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [slotDegree, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [slotDegree, scaledWittWeight, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem indexWeight_eq_scaled_weight [Fact p.Prime] {n : ℕ} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (scaledWittWeight p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [indexWeight, Finsupp.weight_single, Pi.one_apply, one_mul, coordWeight, scaledWittWeight, nsmul_eq_mul]
    push_cast
    ring

private theorem coord_zero_of_weight_nonpos [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : WittMultiIndex
    dep}
    (ha : Finsupp.weight (scaledWittWeight p f) a ≤ 0) {v : CoordIndex dep} (hWitness : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (scaledWittWeight p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • scaledWittWeight p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) hWitness
    simpa [nsmul_eq_mul, scaledWittWeight] using this
  by_contra hNonzero
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm hNonzero)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem wittVariable_hasWittDegreeBound [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight (dep :=
        dep) p f)) (f l) m (wittVariables p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (wittVariables p dep K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := dite_eq_left hj
    rw [h]
    exact WittAuxiliary.X_mem_weightFiltration (R := K) (scaledWittWeight p f) _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, hj]
    rw [h0]
    exact zero_mem _

private theorem constant_hasWittDegreeBound [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight (dep :=
        dep) p f)) 0 m (WittVector.map (C : K →+* CoordPolynomial K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem weight_eq_of_two_sided_bounds [Fact p.Prime] {x : WittVector p (CoordPolynomial K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight p f)) γ m x)
    {γ' : ℤ} (h₂ : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight p
        (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : WittMultiIndex dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (scaledWittWeight p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := WittAuxiliary.mem_weightFiltration_iff.1 (h₁ j hj) a ha
  have e₂ := WittAuxiliary.mem_weightFiltration_iff.1 (h₂ j hj) a ha
  rw [weight_tupleExpWeight_neg] at e₂
  linarith

private theorem approxInverse_hasWittDegreeBound [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : WittAuxiliary.HasWittDegreeBound Φ s m y) (n : ℕ) :
    WittAuxiliary.HasWittDegreeBound Φ (s * ((n - 1 : ℕ) : ℤ)) m (approxInverse p n y) := by
  have ht : WittAuxiliary.HasWittDegreeBound Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa using hy 0 (Nat.zero_le m))
  have hWitness : WittAuxiliary.HasWittDegreeBound Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.neg2
  unfold approxInverse
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ((ht.pow _).mul (hWitness.pow _)).of_eq2 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem linearCombination_hasWittDegreeBound [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight p f)) γ m
      (∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c b) * wittVariables p (fun _ : ι => n) K (l b)) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun b _ =>
    ((constant_hasWittDegreeBound f (c b) m).mul (wittVariable_hasWittDegreeBound f (l b) m)).of_eq2 (by
        rw [hf, zero_add])

theorem linearCombination_support_weights : LinearCombinationWeightSpec := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v hWitness
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := linearCombination_hasWittDegreeBound (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [zero_mul] at hw
    have h0 := coord_zero_of_weight_nonpos hg hw hWitness
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := linearCombination_hasWittDegreeBound (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := linearCombination_hasWittDegreeBound (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := weight_eq_of_two_sided_bounds h₁ h₂ rfl le_rfl ha
    rw [indexWeight_eq_scaled_weight, hw]
    push_cast
    ring

private theorem twistedVariable_hasWittDegreeBound [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight p f)) (f 0 * m +
        f i.succ) m (homogenizedWittFamily p K m N i) :=
  ((approxInverse_hasWittDegreeBound (wittVariable_hasWittDegreeBound (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (wittVariable_hasWittDegreeBound f i.succ m)).of_eq2 (by simp)

theorem twistedVariable_slotDegrees : HomogenizedSlotDegreeSpec := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (slotDegree p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := twistedVariable_hasWittDegreeBound (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := twistedVariable_hasWittDegreeBound (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := weight_eq_of_two_sided_bounds h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [weight_indicator_eq_sum_slotDegree, Finset.sum_singleton] at hw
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

private theorem relationVariable_hasWittDegreeBound [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (scaledWittWeight p f)) (f u) m
      (wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c k) * wittVariables p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (wittVariable_hasWittDegreeBound f u m).add (WittAuxiliary.HasWittDegreeBound.neg2 (((wittVariable_hasWittDegreeBound f e m).mul
    (linearCombination_hasWittDegreeBound (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).of_eq2 (by ring)))

theorem relationVariable_slotDegrees : RelationSlotDegreeSpec := by
  intro p _ K _ ι _ n N c u e y hCoeff hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (slotDegree p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := relationVariable_hasWittDegreeBound (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := relationVariable_hasWittDegreeBound (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← weight_indicator_eq_sum_slotDegree]
    exact weight_eq_of_two_sided_bounds h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v hWitness => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have huMem : u ∈ A := Finset.mem_insert_self _ _
    have heMem : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := relationVariable_hasWittDegreeBound (n := n) c u e y g
      (fun k => by simp only [g, if_pos huMem, if_pos heMem, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    simp only [g, if_pos huMem, zero_mul] at hw
    have h0 := coord_zero_of_weight_nonpos hg hw hWitness
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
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
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ArithBounds.SubspaceTheorem2
