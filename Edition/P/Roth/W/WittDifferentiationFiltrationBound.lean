/- Reading edition
Builds a multiplicative coefficientwise filtration and uses Witt addition to show that
differentiation lowers the filtration threshold by at most the derivative weight bound.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section weightIdeal2
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (CoordPolynomial K dep)}

theorem index_weight_one_single_one (v : CoordIndex dep) :
    indexWeight p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [indexWeight, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, coordWeight]

theorem one_mem_weight_ideal_of_nonpos {t : ℝ} (ht : t ≤ 0) : (1 : CoordPolynomial K dep) ∈ weightIdeal2 p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_weightedDegGeOne]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [indexWeight] using ht

theorem mem_weight_ideal_of_nonpos {t : ℝ} (ht : t ≤ 0) (Q : CoordPolynomial K dep) : Q ∈ weightIdeal2 p K dep n f t := by
  simpa using (weightIdeal2 p K dep n f t).mul_mem_left Q (one_mem_weight_ideal_of_nonpos ht)

theorem weight_ideal_antitone {s t : ℝ} (h : s ≤ t) : weightIdeal2 p K dep n f t ≤ weightIdeal2 p K dep n f s := by
  unfold weightIdeal2
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_weightedDegGeOne] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem weight_ideal_mul_le (s t : ℝ) :
    weightIdeal2 p K dep n f s * weightIdeal2 p K dep n f t ≤ weightIdeal2 p K dep n f (s + t) := by
  unfold weightIdeal2
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_weight_ge hA hB, by simp⟩

theorem coeff_mem_weight_ideal {j : ℕ} (hj : j < n) :
    f.coeff j ∈ weightIdeal2 p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : CoordIndex (fun _ : Unit => n)) : CoordPolynomial K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact ev_X _ _⟩)
  rw [mem_weightedDegGeOne]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (index_weight_one_single_one (p := p) (dep := fun _ : Unit => n) (⟨((), j), hj⟩ : CoordIndex (fun _ : Unit => n))).ge

variable (p K dep n f) in
def weightedCoeffSubgroup2 (t : ℝ) : AddSubgroup (CoordPolynomial (CoordPolynomial K dep) dep) where
  carrier := {G | ∀ J : WittMultiIndex dep, G.coeff J ∈ weightIdeal2 p K dep n f (t - indexWeight p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : CoordPolynomial (CoordPolynomial K dep) dep).coeff J = 0 from map_zero (lcoeff (CoordPolynomial K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (CoordPolynomial K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (CoordPolynomial K dep) J) G]
    exact neg_mem (hG J)

theorem mem_weighted_coeff_subgroup_iff {t : ℝ} {G : CoordPolynomial (CoordPolynomial K dep) dep} :
    G ∈ weightedCoeffSubgroup2 p K dep n f t ↔ ∀ J : WittMultiIndex dep, G.coeff J ∈ weightIdeal2 p K dep n f (t -
        indexWeight p 1 J) := Iff.rfl

theorem mem_weighted_coeff_subgroup_of_nonpos {t : ℝ} (ht : t ≤ 0) (G : CoordPolynomial (CoordPolynomial K dep) dep) :
    G ∈ weightedCoeffSubgroup2 p K dep n f t :=
  mem_weighted_coeff_subgroup_iff.2 fun J => mem_weight_ideal_of_nonpos
    (by linarith [indexWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem weighted_coeff_subgroup_antitone {s t : ℝ} (h : s ≤ t) : weightedCoeffSubgroup2 p K dep n f t ≤
    weightedCoeffSubgroup2 p K dep n f s :=
  fun _ hG => mem_weighted_coeff_subgroup_iff.2 fun J => weight_ideal_antitone (by linarith) (mem_weighted_coeff_subgroup_iff.1 hG J)

theorem mul_mem_weighted_coeff_subgroup {s t : ℝ} {G H : CoordPolynomial (CoordPolynomial K dep) dep} (hG :
    G ∈ weightedCoeffSubgroup2 p K dep n f s)
    (hH : H ∈ weightedCoeffSubgroup2 p K dep n f t) : G * H ∈ weightedCoeffSubgroup2 p K dep n f (s + t) := by
  classical
  rw [mem_weighted_coeff_subgroup_iff]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hIndexJ : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - indexWeight p 1 J = (s - indexWeight p 1 x.1) + (t - indexWeight p 1 x.2) := by
    rw [← hIndexJ, multiIndexWeight_add]
    ring
  rw [hd]
  exact weight_ideal_mul_le _ _ (Ideal.mul_mem_mul (mem_weighted_coeff_subgroup_iff.1 hG x.1) (mem_weighted_coeff_subgroup_iff.1 hH x.2))

theorem pow_mem_weighted_coeff_subgroup {t : ℝ} {G : CoordPolynomial (CoordPolynomial K dep) dep} (hG :
    G ∈ weightedCoeffSubgroup2 p K dep n f t) (k : ℕ) :
    G ^ k ∈ weightedCoeffSubgroup2 p K dep n f (k * t) := by
  induction k with
  | zero => exact mem_weighted_coeff_subgroup_of_nonpos (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_weighted_coeff_subgroup ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem prod_mem_weighted_coeff_subgroup {σ : Type} (s : Finset σ) (g : σ → CoordPolynomial (CoordPolynomial K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ weightedCoeffSubgroup2 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ weightedCoeffSubgroup2 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_weighted_coeff_subgroup_of_nonpos (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weighted_coeff_subgroup (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end weightIdeal2

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (PrimeCoordinates.PrimeFieldClosure p)}

variable (p n α β) in
def linearFormFiltration2 : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n)) where
  F x := weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β)
      (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := mem_weighted_coeff_subgroup_of_nonpos (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mul_mem_weighted_coeff_subgroup ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p / (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n
        (wittLinearForm p n α β) (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem linear_form_filtration_neg_pow (j : ℕ) : (linearFormFiltration2 p n α β).F (-1 * (p : ℤ) ^ j) =
    weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β)
        ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem has_witt_degree_bound_zero (m : ℕ) (a : WittVector p (CoordPolynomial (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration2 p n α β) 0 m a :=
  fun _ _ => mem_weighted_coeff_subgroup_of_nonpos (by simp) _

theorem witt_variables_has_degree_bound_neg_one (m : ℕ) (l : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration2 p n α β) (-1) m (wittVariables p (binaryDepth n)
        (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) l) := by
  intro j _
  rw [linear_form_filtration_neg_pow]
  by_cases hj : j < n
  · have hc : (wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : CoordIndex (binaryDepth n)) : CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n)) := by
      simp [wittVariables, binaryDepth, hj]
    rw [hc, mem_weighted_coeff_subgroup_iff]
    intro J
    erw [coeff_X']
    split_ifs with hIndexJ
    · subst hIndexJ
      exact one_mem_weight_ideal_of_nonpos (sub_nonpos.2
        (index_weight_one_single_one (p := p) (dep := binaryDepth n) (⟨(l, j), hj⟩ : CoordIndex (binaryDepth n))).ge)
    · exact zero_mem _
  · have hc : (wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (binaryDepth n)) l).coeff j = 0 := by
      simp [wittVariables, binaryDepth, hj]
    rw [hc]
    exact zero_mem _

theorem map_C_linear_form_has_witt_degree_bound {m : ℕ} (hm : m < n) :
    WittAuxiliary.HasWittDegreeBound (linearFormFiltration2 p n α β) (-1) m
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
        (wittLinearForm p n α β)) := by
  intro j hj
  rw [linear_form_filtration_neg_pow, WittVector.map_coeff, mem_weighted_coeff_subgroup_iff]
  intro J
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [show indexWeight p 1 (0 : WittMultiIndex (binaryDepth n)) = 0 by simp [indexWeight], sub_zero]
    exact coeff_mem_weight_ideal (hj.trans_lt hm)
  · exact zero_mem _

theorem pullback_linear_coeff_mem_weighted_subgroup {j : ℕ} (hj : j < n) :
    wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((wittLinearForm p n α β).coeff j) ∈
      weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β)
          ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WittVector.map (wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))) γ) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))) γ) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
          (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
        (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
      WittVector.truncate n
        (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
            (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
          (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) l) + wittVariables p (binaryDepth n)
              (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) l) :=
    fun l => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := binaryDepth n)
      (CoordinateFamily.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (binaryDepth n) →+* CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (binaryDepth n)) (binaryDepth n))
        (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) + wittVariables p (binaryDepth n)
            (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))) l
  have key : WittVector.truncate n
      (WittVector.map (wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) :
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n)) (wittLinearForm p n α β)) =
      WittVector.truncate n
        (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
            (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
          (wittLinearForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) α *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 0 +
          WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) β *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 1)) := by
    simp only [wittLinearForm, map_add, map_mul, hα, hα', ht]
    ring
  have hc : wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) ((wittLinearForm p n α β).coeff j) =
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
          (wittLinearForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) α *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 0 +
          WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) β *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : WittAuxiliary.HasWittDegreeBound (linearFormFiltration2 p n α β) (-1) j
      (WittVector.map (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →+* CoordPolynomial
          (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))
          (wittLinearForm p n α β) +
        (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) α *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 0 +
          WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
              (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n))) β *
            wittVariables p (binaryDepth n) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) 1)) :=
    (map_C_linear_form_has_witt_degree_bound hj).add ((((has_witt_degree_bound_zero j _).mul
        (witt_variables_has_degree_bound_neg_one j 0)).add
      ((has_witt_degree_bound_zero j _).mul (witt_variables_has_degree_bound_neg_one j 1))).of_eq2 (by norm_num))
  have h := hI j le_rfl
  rw [linear_form_filtration_neg_pow] at h
  rw [hc]
  exact h

theorem pullback_ev_mem_weighted_coeff_subgroup {ν : ℝ} {A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n)}
    (hA : A ∈ weightAtLeast p (fun _ : Unit => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ν) :
    wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
            (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittLinearForm p n α β) A) ∈
      weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β) ν := by
  rw [mem_weightedDegGeOne] at hA
  have hSupport : ∀ a ∈ A.support, wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittLinearForm p n α β) (monomial a (A.coeff a))) ∈
        weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β) ν := by
    intro a ha
    have hResidue := prod_mem_weighted_coeff_subgroup (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := binaryDepth n) (n := n)
      (f := wittLinearForm p n α β) a.support
      (fun v => wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
          ((wittLinearForm p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => pow_mem_weighted_coeff_subgroup (pullback_linear_coeff_mem_weighted_subgroup v.2) _)
    have hSumFormula : indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
    have heq : wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittLinearForm p n α β) (monomial a (A.coeff a))) =
        algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (CoordPolynomial
            (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) (binaryDepth n)) (A.coeff a) *
          ∏ v ∈ a.support, wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
              ((wittLinearForm p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine weighted_coeff_subgroup_antitone ?_ (mul_mem_weighted_coeff_subgroup (mem_weighted_coeff_subgroup_of_nonpos (t :=
        0) le_rfl _) hResidue)
    rw [zero_add, ← hSumFormula]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hSupport
end linear

theorem derivative_mem_wittIdeal_sub_weight : LinearIdealDerivativeBound := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) Q ∈
      weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β) ν := by
    unfold weightIdeal2 at hQ
    refine Submodule.span_induction
      (p := fun x _ => wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) x ∈
        weightedCoeffSubgroup2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact pullback_ev_mem_weighted_coeff_subgroup hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mul_mem_weighted_coeff_subgroup (mem_weighted_coeff_subgroup_of_nonpos (t :=
          0) le_rfl (wittAdditionPullback p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) r)) hx
      rwa [zero_add] at h
  rw [diff_eq_coeff_addition_pullback]
  exact weight_ideal_antitone (by linarith) (mem_weighted_coeff_subgroup_iff.1 hcop I)

end ArithmeticCore.Roth2
